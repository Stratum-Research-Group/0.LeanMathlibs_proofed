import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.AdicApprox
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BallChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartMapSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OpenUnitBallIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ}

theorem chartIso_toQuotient_prod_coordinate_pow_eq_monomial {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) :
    c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ c.C.monomial := by
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_pow, c.hx]

end

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
theorem ballExpansionChartMapExists_of_idealNormPosOfConstantOnBall [FaithfulSMul Λ K] (hM : ModelProperties Λ) (hNP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.IdealNormPosOfConstantOnBall Vp t F) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallExpansionChartMapExists Vp t F := by
  classical
  intro hAC V W I hV hW hI hWo P hP r hr0 hr1 hball c c' L j' τ' hA hσ hlift τ J hτ hJ ρ hρ
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hpos := hNP hAC V W I hV hW hI hWo P hP r hr0 hr1 hball
  have hChartLiftP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P (j'.comp L.Φ) τ :=
    ⟨fun a ha => hlift.1 a (hA ha), hτ, fun a s hs => hlift.2.2 ⟨a, hA a.2⟩ (L.Φ s) (hσ a a.2 (hA a.2) s hs)⟩
  obtain ⟨hh, hPhi⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp c.n c.S c.C (j'.comp L.Φ) τ J hτ hJ
  have hρ0 : ρ ≠ 0 := fun h0 => by rw [h0, map_zero, NNReal.coe_zero] at hρ; linarith
  have hr' : Vp.v ρ = r.toNNReal := by rw [← hρ, Real.toNNReal_coe]
  obtain ⟨B, R', θ, hR'W, hR'B, hcR', hAB, hθ, rPB⟩ :=
    exists_subalgebra_quotientHom_of_isChartLift Vp F hM hCy V W I hV hI hWo P hP r hball hpos c (j'.comp L.Φ) τ hChartLiftP J hJ hh hPhi ρ hρ0 hr'
  have hΦ : rescaleByTeichmuller ρ (J (c.C.definingEquation p)) = distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh) := by rw [hPhi, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries]
  have hIeq : Ideal.span {rescaleByTeichmuller ρ (J (c.C.definingEquation p))} = Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)} := by rw [hΦ]
  have hπv : Vp.v (∏ i, τ i ^ c.C.α i) < 1 := hτ.2.2
  have hπ0 : (∏ i, τ i ^ c.C.α i) ≠ 0 := hτ.2.1
  have hξ0 : constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)) = j' (L.Φ (c.C.definingEquation p)) := by
    rw [← hΦ, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller]; exact hJ.1 _
  have hdj' : IsDistinguished Vp (j' (c'.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c'.n c'.S c'.C j' τ' hlift.2.1
  have hspan : Ideal.span {constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh))} = Ideal.span {j' (c'.C.definingEquation p)} := by
    rw [hξ0, L.map_equation_eq_unit_mul, map_mul]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  have hd0 : IsDistinguished Vp (constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh))) := by
    rw [hξ0]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C (j'.comp L.Φ) τ hτ
  have hΦP : Ideal.span {P.ξ} = Ideal.span {constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh))} := by
    rw [hspan]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation hCy hlift
  have hΦmem : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)) ∈ Ideal.span {P.ξ} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, hΦP]; exact Ideal.mem_span_singleton_self _
  haveI hdomP : IsDomain (UntiltRing Vp P.ξ) := (hCy P.ξ P.dist).2.1
  obtain ⟨𝔭, h𝔭, rfl⟩ := hR'B
  have hunit : ∀ b : B, b ∉ 𝔭 → IsUnit (θ b) := by
    intro b hb
    have hU : IsUnitIn (localizationAt B 𝔭) (b : K) := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_localizationAt_of_not_mem hb
    have hb1 := hcR'.2 b (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2)
    have hv1 : P.seminorm b = 1 := le_antisymm hb1.1 (not_lt.1 fun hlt => (hb1.2.1 hlt) hU)
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (θ b)
    have e := valuation_eq_untiltNorm_of_mk_eq hCy (rPB b) hg
    rw [hv1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hΦP, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at e
    obtain ⟨w, k, hw, hgk⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp c.n (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh) g hπv (by exact_mod_cast e.symm)
    rw [← hg, hgk, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul,
      add_zero]
    exact hw.map _
  let _ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt B 𝔭
  haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt B 𝔭 h𝔭
  let θ' : localizationAt B 𝔭 →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)} :=
    IsLocalization.lift (M := 𝔭.primeCompl) (g := θ) (fun y => hunit y y.2)
  have hθ'B : ∀ b : B, θ' (algebraMap B _ b) = θ b := fun b => IsLocalization.lift_eq _ _
  have hcoe : ∀ b : B, ((algebraMap B (localizationAt B 𝔭) b : localizationAt B 𝔭) : K) = (b : K) := fun _ => rfl
  have rPR : ∀ x : localizationAt B 𝔭, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P x x := by
    intro x
    obtain ⟨a, b, hb, hab⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt B 𝔭 h𝔭 x x.2
    have rb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P (b : K) (algebraMap B _ b) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_congr (rPB b) (hθ'B b)
    have ra : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P (a : K) (algebraMap B _ a) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_congr (rPB a) (hθ'B a)
    have e2 : x * algebraMap B _ b = algebraMap B _ a :=
      Subtype.ext (by rw [Subalgebra.coe_mul, hcoe, hcoe]; exact hab)
    have rxy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.ReadsThroughBallPoint θ' (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n) P ((x : K) * (b : K))
        (x * algebraMap B _ b) := by
      rw [e2, hab]; exact ra
    have hne : P.η ⟨b, rb.1⟩ ≠ 0 :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.eval_ne_zero_of_isUnit hΦmem rb (by rw [hθ'B]; exact hunit b hb)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.DistinguishedQuotient.readsThroughBallPoint_of_mul rb hne rxy (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb)
  obtain ⟨⟨W2, hW2, hWW2⟩, -, -, -⟩ := hW
  have hc' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.isCenter_localizationAt_openUnitBallIdeal_of_isChartLift hCy hlift hdj'
  have hxeq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.eq_of_isCenter_of_mem (hM.var hW2).1 (hWW2.1 (c'.sub ⟨_, inferInstance, rfl⟩)) (hWW2.1 hR'W) hc' hcR'
  have hA'R : c'.A ≤ localizationAt B 𝔭 := by rw [← hxeq]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _
  let θ0 : c'.A →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)} :=
    θ'.comp (Subalgebra.inclusion hA'R).toRingHom
  have hF1 : ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      θ0 ⟨a, hA a.2⟩ = Ideal.Quotient.mk _ (rescaleByTeichmuller ρ (J s)) := by
    intro a s hs
    have e : Subalgebra.inclusion hA'R ⟨(a : K), hA a.2⟩ = algebraMap B (localizationAt B 𝔭) ⟨a, hAB a.2⟩ := Subtype.ext rfl
    show θ' (Subalgebra.inclusion hA'R ⟨(a : K), hA a.2⟩) = _
    rw [e, hθ'B]; exact hθ a (hAB a.2) s hs
  have hF2 : ∀ (a : c'.A) (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)),
      Ideal.Quotient.mk _ s = c'.fch.ι a → Ideal.Quotient.mk _ g = θ0 a →
      constantCoeff g - j' s ∈ Ideal.span {j' (c'.C.definingEquation p)} := by
    intro a s g hs hg
    obtain ⟨hx, hr⟩ := rPR (Subalgebra.inclusion hA'R a)
    have e1 := hr g hg
    obtain ⟨h1, h2⟩ := hlift.2.2 a s hs
    have e3 : algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom c.n g)) =
        algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j' s)) := by rw [e1, h2]; rfl
    have e4 := IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) e3
    rw [Ideal.Quotient.eq, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter.span_untiltGenerator_eq_span_definingEquation hCy hlift, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at e4
    exact e4
  set a0' : c'.A := ∏ i, c'.xA i ^ c'.C.α i with ha0'
  have hιa0' : c'.fch.ι a0' = Ideal.Quotient.mk _ c'.C.monomial := chartIso_toQuotient_prod_coordinate_pow_eq_monomial c'
  have hs : ∀ (m : ℕ) (q : c'.S ⧸ Ideal.span {c'.C.definingEquation p}), ∃ r y, q - c'.fch.ι r = c'.fch.ι a0' ^ m * y := by
    intro m q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, y, hry⟩ := (c'.fch.modπ m).1 s
    exact ⟨r, Ideal.Quotient.mk _ y, by rw [hry, hιa0', ← map_pow, ← map_mul]⟩
  have hi : ∀ (m : ℕ) (r : c'.A) (y : c'.S ⧸ Ideal.span {c'.C.definingEquation p}),
      c'.fch.ι r = c'.fch.ι a0' ^ m * y → ∃ z, r = a0' ^ m * z := by
    intro m r y hry
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm := (c'.fch.modπ m).2 r ⟨y', by rw [hry, hιa0', ← map_pow, ← map_mul]⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
    obtain ⟨z, hz⟩ := hm
    exact ⟨z, by rw [← hz, mul_comm]⟩
  obtain ⟨U, hU, hUe⟩ := exists_isUnit_rescaleByTeichmuller_map_monomial_eq Vp hτ hJ (fun _ => ρ)
  set a0c : c.A := ∏ i, c.xA i ^ c.C.α i with ha0c
  have hιa0c : c.fch.ι a0c = Ideal.Quotient.mk _ c.C.monomial := chartIso_toQuotient_prod_coordinate_pow_eq_monomial c
  have hσa : Ideal.Quotient.mk _ (L.Φ c.C.monomial) = c'.fch.ι ⟨a0c, hA a0c.2⟩ :=
    hσ a0c a0c.2 (hA a0c.2) c.C.monomial hιa0c.symm
  have hθa0c : θ0 ⟨a0c, hA a0c.2⟩ = Ideal.Quotient.mk _
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ i ^ c.C.α i))) * Ideal.Quotient.mk _ U := by
    rw [hF1 a0c c.C.monomial hιa0c.symm, ← map_mul, ← hUe]; rfl
  obtain ⟨uw, huw⟩ := L.wπ_unit
  obtain ⟨r1, y1, hr1⟩ := (c'.fch.modπ 1).1 (↑uw⁻¹ : c'.S)
  have hι1 : c'.fch.ι (a0' - ⟨a0c, hA a0c.2⟩ * r1) = c'.fch.ι a0' ^ 2 * Ideal.Quotient.mk _ (L.wπ * y1) := by
    have e5 : Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) (L.Φ c.C.monomial) =
        Ideal.Quotient.mk _ c'.C.monomial * Ideal.Quotient.mk _ L.wπ := by
      rw [← map_mul]; congr 1; exact L.hπ
    have e6 : Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) L.wπ * Ideal.Quotient.mk _ (↑uw⁻¹ : c'.S) = 1 := by
      rw [← map_mul, ← huw, Units.mul_inv, map_one]
    have e7 : c'.fch.ι r1 = Ideal.Quotient.mk _ (↑uw⁻¹ : c'.S) -
        Ideal.Quotient.mk _ c'.C.monomial * Ideal.Quotient.mk _ y1 := by
      rw [← map_mul, ← pow_one c'.C.monomial, ← hr1]; ring
    rw [map_sub, map_mul, ← hσa, e5, hιa0', e7]
    simp only [map_mul]
    linear_combination (-(Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) c'.C.monomial)) * e6
  obtain ⟨z, hz⟩ := hi 2 _ _ hι1
  have e8 : a0' * (1 - a0' * z) = ⟨a0c, hA a0c.2⟩ * r1 := by linear_combination hz
  have hdeg : untiltNorm Vp (j' (c'.C.definingEquation p)) (j' c'.C.monomial) < 1 := by
    obtain ⟨Wu, hWu, hWe⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hlift.2.1
    obtain ⟨hT1, hmul1, -, -, -, -, -, -, -, hU1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdj'
    show untiltNorm Vp _ (j' (∏ i, c'.C.coord i ^ c'.C.α i)) < 1
    rw [hWe, hmul1, hT1, hU1 _ hWu, mul_one]; exact hlift.2.1.2.2
  obtain ⟨Ga, hGa⟩ := Ideal.Quotient.mk_surjective (θ0 a0')
  obtain ⟨Gz, hGz⟩ := Ideal.Quotient.mk_surjective (θ0 z)
  have hGa1 : untiltNorm Vp (constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh))) (constantCoeff Ga) < 1 := by
    have hm := hF2 a0' c'.C.monomial Ga hιa0'.symm hGa
    obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdj'
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan, hcong _ _ hm]; exact hdeg
  have hunitz : IsUnit (θ0 (1 - a0' * z)) := by
    have h := AdicApproximation.isUnit_mk_one_sub_mul Vp hπv (rescaleByTeichmuller ρ hh) Ga Gz hd0 hGa1
    rw [map_sub, map_one, map_mul] at h
    rwa [map_sub, map_one, map_mul, ← hGa, ← hGz]
  obtain ⟨uz, huz⟩ := hunitz
  have hT : ∃ w, θ0 a0' = Ideal.Quotient.mk _
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, τ i ^ c.C.α i))) * w := by
    refine ⟨Ideal.Quotient.mk _ U * θ0 r1 * uz.inv, ?_⟩
    have e9 := congrArg θ0 e8
    rw [map_mul, map_mul, hθa0c, ← huz] at e9
    calc θ0 a0' = θ0 a0' * uz.val * uz.inv := by rw [mul_assoc, uz.val_inv, mul_one]
      _ = _ := by rw [e9]; ring
  obtain ⟨ι, hι⟩ := AdicApproximation.exists_ringHom_comp_eq_of_isAdicApprox (ιf := c'.fch.ι) (a0 := a0') (θ := θ0) hs hi hT
    (fun f hf => AdicApproximation.exists_limit_of_teichmuller_pow_dvd_sub Vp hπ0 hπv _ f hf) (fun x hx => AdicApproximation.eq_zero_of_forall_teichmuller_pow_dvd Vp hπ0 hπv (rescaleByTeichmuller ρ hh) x hx)
  have hspanM : constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)) ∈ Ideal.span {j' (c'.C.definingEquation p)} :=
    hspan ▸ Ideal.mem_span_singleton_self _
  have hC2 : ∀ (s : c'.S) (g : MvPowerSeries (Fin c.n) (WittVector p O)),
      Ideal.Quotient.mk _ g = ι (Ideal.Quotient.mk _ s) →
      constantCoeff g - j' s ∈ Ideal.span {j' (c'.C.definingEquation p)} := by
    intro s g hg
    refine AdicApproximation.mem_span_singleton_of_forall_sub_pow_mul_mem Vp hdj' hdeg fun m => ?_
    obtain ⟨r, y, hry⟩ := (c'.fch.modπ m).1 s
    obtain ⟨G1, hG1⟩ := Ideal.Quotient.mk_surjective (θ0 r)
    obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective (ι (Ideal.Quotient.mk _ y))
    have hsr : Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) (s - c'.C.monomial ^ m * y) = c'.fch.ι r := by
      rw [map_sub, ← hry]; ring
    have hsq : Ideal.Quotient.mk (Ideal.span {c'.C.definingEquation p}) s =
        c'.fch.ι r + c'.fch.ι a0' ^ m * Ideal.Quotient.mk _ y := by
      rw [hιa0', ← map_pow, ← map_mul, ← hry]; ring
    have h1 := hF2 r _ G1 hsr hG1
    have h2 := hF2 a0' c'.C.monomial Ga hιa0'.symm hGa
    have hpw : constantCoeff Ga ^ m - j' c'.C.monomial ^ m ∈ Ideal.span {j' (c'.C.definingEquation p)} :=
      Ideal.mem_span_singleton.2 (dvd_trans (Ideal.mem_span_singleton.1 h2) (sub_dvd_pow_sub_pow _ _ m))
    have e10 : ι (Ideal.Quotient.mk _ s) = θ0 r + θ0 a0' ^ m * ι (Ideal.Quotient.mk _ y) := by
      rw [hsq, map_add, map_mul, map_pow, hι, hι]
    have e11 : Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)}) (g - (G1 + Ga ^ m * H)) = 0 := by
      rw [map_sub, map_add, map_mul, map_pow, hG1, hGa, hH, hg, e10, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at e11
    obtain ⟨k, hk⟩ := e11
    have hc := congrArg constantCoeff hk
    rw [map_mul, map_sub, map_add, map_mul, map_pow] at hc
    rw [map_sub, map_mul, map_pow] at h1
    refine ⟨constantCoeff H - j' y, ?_⟩
    have key : constantCoeff g - j' s - j' c'.C.monomial ^ m * (constantCoeff H - j' y) =
        (constantCoeff G1 - (j' s - j' c'.C.monomial ^ m * j' y)) +
          (constantCoeff Ga ^ m - j' c'.C.monomial ^ m) * constantCoeff H +
          constantCoeff k * constantCoeff (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)) := by
      linear_combination -hc
    rw [key]
    exact Ideal.add_mem _ (Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ hpw)) (Ideal.mul_mem_left _ _ hspanM)
  have hC1 : ∀ s : c.S, ι (Ideal.Quotient.mk _ (L.Φ s)) = Ideal.Quotient.mk _ (rescaleByTeichmuller ρ (J s)) := by
    haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff.isHausdorff_quotient_of_isDistinguished Vp (distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)) hd0
    have hp : ((p : ℕ) : MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)}) ^ 1 ∈
        Ideal.map (Ideal.Quotient.mk _) (Ideal.span {C (p : WittVector p O)} ⊔
          RingHom.ker (constantCoeff (σ := Fin c.n) (R := WittVector p O))) := by
      rw [pow_one, ← map_natCast (Ideal.Quotient.mk _), ← map_natCast (C (σ := Fin c.n) (R := WittVector p O))]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hinj := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.injective_toReductionWithLiftedGenerators (t := fun i => c.C.coord i)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis (show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPAdicPBasisPair p (fun i => c.C.coord i) from c.C.fpair).2.2) _ hp
      (Ideal.map (Ideal.Quotient.mk _) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal (Fin c.n) (WittVector p O)))
      (Ideal.map_mono le_sup_right)
    have ht : ∀ i, (ι.comp ((Ideal.Quotient.mk _).comp L.Φ)) (c.C.coord i) =
        ((Ideal.Quotient.mk _).comp ((rescaleByTeichmuller ρ).comp J)) (c.C.coord i) := by
      intro i
      have hx := (c.hx i).symm
      simp only [RingHom.comp_apply]
      rw [hσ (c.xA i : K) (c.xA i).2 (hA (c.xA i).2) (c.C.coord i) hx, hι]
      exact hF1 (c.xA i) (c.C.coord i) hx
    have hI : ∀ s, (ι.comp ((Ideal.Quotient.mk _).comp L.Φ)) s -
        ((Ideal.Quotient.mk _).comp ((rescaleByTeichmuller ρ).comp J)) s ∈
        Ideal.map (Ideal.Quotient.mk _) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.augmentationIdeal (Fin c.n) (WittVector p O)) := by
      intro s
      simp only [RingHom.comp_apply]
      obtain ⟨g1, hg1⟩ := Ideal.Quotient.mk_surjective (ι (Ideal.Quotient.mk _ (L.Φ s)))
      have hm := hC2 (L.Φ s) g1 hg1
      have hcs : constantCoeff (rescaleByTeichmuller ρ (J s)) = j' (L.Φ s) := by
        rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller]; exact hJ.1 s
      rw [← hcs, ← hspan, Ideal.mem_span_singleton'] at hm
      obtain ⟨y, hy⟩ := hm
      rw [← hg1, ← map_sub]
      have e : Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh)}) (g1 - rescaleByTeichmuller ρ (J s)) =
          Ideal.Quotient.mk _ (g1 - rescaleByTeichmuller ρ (J s) - distinguishedPowerSeries (∏ i, τ i ^ c.C.α i) (rescaleByTeichmuller ρ hh) * C y) := by
        rw [map_sub _ (g1 - rescaleByTeichmuller ρ (J s)), map_mul,
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, sub_zero]
      rw [e]
      refine Ideal.mem_map_of_mem _ ?_
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker, map_sub, map_sub, map_mul, constantCoeff_C, ← hy]; ring
    have heq : ι.comp ((Ideal.Quotient.mk _).comp L.Φ) = (Ideal.Quotient.mk _).comp ((rescaleByTeichmuller ρ).comp J) := by
      apply hinj
      exact Subtype.ext (Prod.ext (RingHom.ext fun s => Ideal.Quotient.eq.mpr (hI s)) (funext ht))
    intro s
    exact RingHom.congr_fun heq s
  refine ⟨(Ideal.quotEquivOfEq hIeq).symm.toRingHom.comp ι, fun s => ?_, fun s g hg => hC2 s g ?_⟩
  · show (Ideal.quotEquivOfEq hIeq).symm (ι _) = _
    rw [hC1, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
  · have := congrArg (Ideal.quotEquivOfEq hIeq) hg
    rw [Ideal.quotEquivOfEq_mk] at this
    rw [this]
    show Ideal.quotEquivOfEq hIeq ((Ideal.quotEquivOfEq hIeq).symm _) = _
    rw [RingEquiv.apply_symm_apply]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.BallExpansionCoordinates
