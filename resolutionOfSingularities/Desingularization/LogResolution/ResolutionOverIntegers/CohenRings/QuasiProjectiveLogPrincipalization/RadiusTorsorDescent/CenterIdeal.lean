import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallCoordinatesOfVanishing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialTeichmullerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BasicExamples
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenBallConstantCoeff
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.VanishingOnBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem eq_zero_of_mul_mem_span_definingEquation {p n : ℕ} {S R : Type u} [CommRing S] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {C : StrictLogChart p n S} {πI : Ideal R} (f : ChartOfAffine C R πI) (P : Ideal S) [hP : P.IsPrime] (hF : C.definingEquation p ∈ P)
    (hx : C.monomial ∈ P) {t s : S} {a : R} (hs : Ideal.Quotient.mk _ s = f.ι a) (ht : t ∉ P)
    (hts : t * s ∈ Ideal.span {C.definingEquation p}) : a = 0 := by
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) ≤ P := by
    rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hF
  have hP' := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) Ideal.Quotient.mk_surjective hker
  set P' := P.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) with hP'e
  have hmem : ∀ z, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) z ∈ P' ↔ z ∈ P := fun z => by
    rw [← Ideal.mem_comap, hP'e, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker]
  let q : Ideal R := P'.comap f.ι
  have hπq : πI ≤ q := Ideal.map_le_iff_le_comap.1 (by
    rw [f.hπ, Ideal.span_singleton_le_iff_mem]; exact (hmem _).2 hx)
  have hne : πI.map (algebraMap R (Localization.AtPrime q)) ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime q)).ne_top (top_le_iff.1 (by
      rw [← h, ← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hπq))
  have h0 : algebraMap R (Localization.AtPrime q) a ∈ ⨅ m, πI.map (algebraMap R (Localization.AtPrime q)) ^ m := by
    refine Ideal.mem_iInf.2 fun m => ?_
    obtain ⟨r, y, hr⟩ := (f.modπ (m + 1)).1 t
    have hrq : r ∉ q := fun h => ht ((hmem t).1 (by
      rw [← sub_add_cancel (Ideal.Quotient.mk _ t) (f.ι r), hr]
      exact add_mem ((hmem _).2 (P.mul_mem_right _ (P.pow_mem_of_mem hx _ m.succ_pos))) h))
    have hra : r * a ∈ πI ^ (m + 1) := (f.modπ (m + 1)).2 _ ⟨-(y * s), by
      have h1 := Ideal.Quotient.eq_zero_iff_mem.2 hts
      rw [map_mul, hs] at h1
      have h2 : f.ι r = Ideal.Quotient.mk _ t - Ideal.Quotient.mk _ (C.monomial ^ (m + 1) * y) := by rw [← hr]; ring
      rw [map_mul, h2, sub_mul, h1, ← hs, ← map_mul, zero_sub, ← map_neg]; congr 1; ring⟩
    have h3 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime q)) (Ideal.pow_le_pow_right m.le_succ hra)
    rw [Ideal.map_pow, map_mul] at h3
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (M := q.primeCompl) _ ⟨r, hrq⟩)).1 h3
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne, Ideal.mem_bot] at h0
  exact IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def centerIdeal (Vp : PerfectCompleteValuation p O) {S : Type u} [CommRing S] (j : S →+* WittVector p O) : Ideal S where
  carrier := {s | Vp.v (WittVector.constantCoeff (j s)) < 1}
  add_mem' ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one _)) hx

theorem centerIdeal_isPrime (Vp : PerfectCompleteValuation p O) {S : Type u} [CommRing S] (j : S →+* WittVector p O) : (centerIdeal Vp j).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {x y} h => ?_⟩
  · change Vp.v (WittVector.constantCoeff (j 1)) < 1 at h
    simp at h
  · change Vp.v (WittVector.constantCoeff (j (x * y))) < 1 at h
    by_contra hn
    rw [not_or] at hn
    have h1 := le_antisymm (Vp.le_one _) (not_lt.1 hn.1)
    have h2 := le_antisymm (Vp.le_one _) (not_lt.1 hn.2)
    rw [map_mul, map_mul, map_mul, h1, h2, one_mul] at h
    exact lt_irrefl _ h

set_option maxHeartbeats 800000 in
theorem eqZeroOfVanishesOnBall [IsNoetherianRing Λ] (Vp : PerfectCompleteValuation p O) {j0 : ℕ} (F : EquivariantBoundaryVariety Λ K j0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.EqZeroOfVanishesOnBall Vp F := by
  intro _ _ V _ c jl τ J r s a hs hlift hGG hr0 hvan
  obtain ⟨h, hJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C jl τ J hlift hGG
  have hπ : Vp.v (∏ i, τ i ^ c.C.α i) < 1 := hlift.2.2
  have hrpos : 0 < Vp.v r := pos_iff_ne_zero.2 (fun h0 => hr0 (Vp.eq_zero r h0))
  have hr1 : Vp.v r ≤ 1 := Vp.le_one r
  obtain ⟨ρ, hρ⟩ := Vp.exists_val (Vp.v r / 2) (by positivity)
    ((div_le_self zero_le one_le_two).trans hr1)
  have hρr : Vp.v ρ < Vp.v r := by rw [hρ]; exact NNReal.half_lt_self (ne_of_gt hrpos)
  have hρ1 : Vp.v ρ < 1 := lt_of_lt_of_le hρr hr1
  have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, map_zero] at hρ; exact (ne_of_gt (half_pos hrpos)) hρ.symm
  obtain ⟨ε0, ψ0, hψ0, hrad0, hval⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.existsGenericPoint Vp c.n (∏ i, τ i ^ c.C.α i) ρ h PUnit
    (fun _ => J s) hπ hρ0 hρ1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartExamples.cardinal_pUnit_lt_resClasses Vp)
  obtain ⟨ε₁, hε₁, hεe⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TeichmullerFactorization.exists_eq_mul_of_ballRadius_lt hr0 (lt_of_le_of_lt hrad0 hρr)
  obtain ⟨ψ₁, hψ₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPoint Vp c.n ε₁ hε₁
  have hψeq : ψ0 = ψ₁.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r) := by
    refine Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointUnique Vp c.n ε0 ψ0 _ hψ0 ?_
    have := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TeichmullerMonomialForm.isBallPt_scale_and_radius_lt hψ₁ hr0).1
    have e : ε0 = fun i => r * ε₁ i := funext hεe
    rw [e]; exact this
  have h0 := hvan ε₁ ψ₁ hψ₁
  have hv := hval PUnit.unit
  rw [hψeq, ← hJ] at hv
  simp only [AlgHom.comp_apply, DistinguishedPowerSeriesRescaling.scaleAlgHom_apply] at hv
  rw [h0] at hv
  by_contra hne
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.gaussNorm_ne_zero_of_local Vp c.n c.S c.C jl τ J ρ hlift hGG hρ0 hρ1 s ?_ hv.symm
  intro t ht hts
  have : Algebra.FiniteType Λ c.A := (Subalgebra.fg_iff_finiteType _).1 c.chart.1
  have : IsNoetherianRing c.A := Algebra.FiniteType.isNoetherianRing Λ _
  have := centerIdeal_isPrime Vp jl
  refine hne (eq_zero_of_mul_mem_span_definingEquation c.fch (centerIdeal Vp jl) ?_ ?_ hs ht hts)
  · have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_mul_lt_one_of_isDistinguished Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C jl τ hlift) 1
    rwa [mul_one] at this
  · obtain ⟨W, -, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hlift
    change Vp.v (WittVector.constantCoeff (jl (∏ i, c.C.coord i ^ c.C.α i))) < 1
    rw [hW, map_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (Vp.le_one _)) hπ

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem eqZeroOfVanishesOnBall_cubeTower : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
    ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u)
      [CommRing O] [CharP O p] [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
      (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms V t B T → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsGoodPerfectValuation Λ p κ t V B → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase Λ p t B →
      ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.EqZeroOfVanishesOnBall V (T.X' i).F :=
  fun hB _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ => haveI := hB.isNoetherianRing_of_frobeniusLiftBase; eqZeroOfVanishesOnBall V _

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.VanishingOnBall
