import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TorsorBlowupChartPairs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PullbackOfDominatingPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExistenceOfLogLiftAlongEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TraceDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizationAndRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {mm : ℕ} {tt : Fin mm → k}

theorem coordinate_dvd_monomial_of_mem_logCoords {π : IdealSheaf k L} {U : PointSpace k L} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    ∃ y ∈ c.A, (((∏ l, c.xA l ^ c.C.α l : c.A)) : L) = ((c.xA i : c.A) : L) * y := by
  refine ⟨((c.xA i ^ (c.C.α i - 1) * ∏ l ∈ Finset.univ.erase i, c.xA l ^ c.C.α l : c.A) : L), Subtype.mem _, ?_⟩
  rw [← Subalgebra.coe_mul]
  congr 1
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (c.C.α_pos i hi)]
  exact (Finset.mul_prod_erase _ (fun l => c.xA l ^ c.C.α l) (Finset.mem_univ i)).symm

theorem seminorm_monomial_pos_of_isChartLift (hCy : UntiltFieldIsValued V) {π : IdealSheaf k L} {U : PointSpace k L} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : UntiltPoint V k L tt}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k L) P j τ) :
    0 < P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : L) := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hL (∏ i, c.xA i ^ c.C.α i) (∏ i, c.C.coord i ^ c.C.α i)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  rw [AlgHom.id_apply] at h
  rw [h]
  obtain ⟨W, hW, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CoordinatePowerUnits.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL.2.1
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V P.ξ P.dist
  rw [he, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 W hW, mul_one]
  exact_mod_cast pos_iff_ne_zero.2 (fun h0 => hL.2.1.2.1 (V.eq_zero _ h0))
end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

theorem chartPairOverTorsorBlowupExists_of_frobeniusLiftBase [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hOK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsAdmissibleBase k p tt B)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k) (hX : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartPointExtendsAlongChartMap.{u})
    (hCM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialEqProdChartCoordMulUnit k p κ red s tt φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartPairs.ChartPairOverTorsorBlowupExists V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  haveI : Fact (BoundaryContainsParameters B.F tt) := ⟨hOK.2.1⟩
  intro hAC hCy r₀ D U Uc m hU hUc hlb htl hY P hP c' j' τ' hChartLiftP
  have : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hPt : ValuativePointProperties k := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties k
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq (Vp := V) P
  have hA'1 : c'.A ≤ w.R := fun a ha => hwR ▸ (hChartLiftP.1 a ha).1
  have hA'2 : ∀ f ∈ c'.A, w.v f ≤ 1 := fun f hf => by rw [hwv]; exact (hChartLiftP.1 f hf).2
  obtain ⟨R', hR'sp, hcR'⟩ := hPt.cen_ex hA'1 hA'2
  have hR'V := c'.sub hR'sp
  have hwπ : idealNorm D.X2.F.X D.X2.F.π w < 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_eq_idealNorm ⟨hwR, hwv⟩]; exact hP.2
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.lt_one_of_mem_pullback_of_idealNorm_lt_one D.X2.F w hwπ hcR'
  have h1R' : (1 : D.K₂) ∉ boundaryIdeal D R' := fun h => by
    have := hlt 1 h; rw [w.one] at this; exact lt_irrefl _ this
  obtain ⟨R, hRU, hD, hπeq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartConstruction.exists_dominates_pullback_eq_of_mem_normalizedBlowup V T i D U Uc m hU hlb hY hR'V
  have h1R : (1 : T.Kf (i+1)) ∉ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R := fun h =>
    h1R' (by rw [hπeq]; exact Submodule.subset_span ⟨1, h, map_one _⟩)
  obtain ⟨⟨WU, hWU, hUW⟩, -, hUsnc, -⟩ := hU
  let F₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k (T.Kf (i+1)) (i+1) p tt :=
    ⟨(T.X' (i+1)).F, (T.X' (i+1)).pEq.trans hOK.1,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.chartAxioms k) B.F hOK.2.1 (T.X' (i+1)),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.principal_of_mem_over_sncBase (T.X' (i+1))⟩
  obtain ⟨c, hRc, -⟩ := hZ p κ red e mm s tt φ hB (T.Kf (i+1)) (i+1) F₁ WU U R hWU hUW hRU (hUsnc R hRU) h1R
  have hcAR' : ∀ a ∈ c.A, restrictionHom D a ∈ R' := fun a ha => hD.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hRc ha)
  have hπsub : boundaryIdeal D R' ⊆ spanIn R' {restrictionHom D (((∏ l, c.xA l ^ c.C.α l : c.A)) : T.Kf (i+1))} := by
    rw [hπeq]
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_subset_spanIn ?_
    rintro _ ⟨f, hf, rfl⟩
    have hcpi : pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π R = spanIn R {(((∏ l, c.xA l ^ c.C.α l : c.A)) : T.Kf (i+1))} :=
      c.pi R hRc
    replace hf : f ∈ spanIn R {(((∏ l, c.xA l ^ c.C.α l : c.A)) : T.Kf (i+1))} := by rw [← hcpi]; exact hf
    obtain ⟨r, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization.mem_spanIn_singleton_iff.1 hf
    refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization.mem_spanIn_singleton_iff.2 ⟨⟨restrictionHom D r, hD.1 r.2⟩, ?_⟩
    rw [← hr, map_mul]
  have hx'pos := seminorm_monomial_pos_of_isChartLift hCy hChartLiftP
  have hx'mem : (((∏ l, c'.xA l ^ c'.C.α l : c'.A)) : D.K₂) ∈ boundaryIdeal D R' := by
    rw [c'.pi R' hR'sp]; exact Submodule.subset_span rfl
  have hv0 : P.seminorm 0 = 0 := by
    rw [← hwv]; exact (w.supp 0 (w.R.zero_mem)).2 (fun h => h.2.1 rfl)
  have hmon : ∀ i0 ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (u : D.K₂), u ∈ R' ∧ IsUnitIn R' u ∧
      (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      restrictionHom D ((c.xA i0 : c.A) : T.Kf (i+1)) = (∏ l, ((c'.xA l : c'.A) : D.K₂) ^ a l) * u := by
    intro i0 hi
    obtain ⟨y, hyA, hxy⟩ := coordinate_dvd_monomial_of_mem_logCoords c hi
    have hxiR' : restrictionHom D ((c.xA i0 : c.A) : T.Kf (i+1)) ∈ R' := hcAR' _ (c.xA i0).2
    have hsub : boundaryIdeal D R' ⊆ spanIn R' {restrictionHom D ((c.xA i0 : c.A) : T.Kf (i+1))} := by
      refine hπsub.trans ?_
      rw [hxy, map_mul]
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_singleton_mul_subset (hcAR' _ hyA)
    have hxi0 : restrictionHom D ((c.xA i0 : c.A) : T.Kf (i+1)) ≠ 0 := by
      intro h0
      obtain ⟨r, -, hr⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton (hsub hx'mem)
      rw [h0, mul_zero] at hr
      rw [hr, hv0] at hx'pos; exact lt_irrefl _ hx'pos
    have hmono : restrictionHom D ((c.xA i0 : c.A) : T.Kf (i+1)) ∈ boundaryMonoid (boundaryIdeal D) R' :=
      ⟨hxiR', hxi0, fun f hf => ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hxiR') (hsub hf), 1,
        by rw [pow_one]; exact hsub hf⟩⟩
    exact hCM hB D.K₂ (boundaryIdeal D) _ c' R' hR'sp h1R' _ hmono
  obtain ⟨c'', L, hR''sp, hAle, hσ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbedding.exists_zariskiChart_logLift_of_prime k (T.Kf (i+1)) D.K₂ (restrictionHom D) (i+1) (i+3)
    (T.X' (i+1)).F D.X2.F p U _ c c' R R' hRc hR'sp hD hcAR' h1R' hπeq hmon
  have hc''R' : c''.A ≤ R' := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR''sp
  have hAP : ∀ a ∈ c''.A, (a : D.K₂) ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha =>
    ⟨hwR ▸ hcR'.1 (hc''R' ha), by rw [← hwv]; exact (hcR'.2 a (hc''R' ha)).1⟩
  have hx''pos : 0 < P.seminorm (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : D.K₂) := by
    have hm : (((∏ l, c'.xA l ^ c'.C.α l : c'.A)) : D.K₂) ∈
        spanIn R' {(((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : D.K₂)} := by
      rw [← c''.pi R' hR''sp]; exact hx'mem
    obtain ⟨r, hr, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton hm
    rw [he, ← hwv, w.mul _ (hcR'.1 hr) _ (hcR'.1 (hc''R' (Subtype.mem _)))] at hx'pos
    rw [← hwv]
    rcases (w.nonneg (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : D.K₂)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hx'pos; exact absurd hx'pos (lt_irrefl _)
  have hxi : ∀ i0 ∈ c''.C.xs, 0 < P.seminorm ((c''.xA i0 : c''.A) : D.K₂) := by
    intro i0 hi
    obtain ⟨y, hyA, hxy⟩ := coordinate_dvd_monomial_of_mem_logCoords c'' hi
    rw [← hwv]
    rcases (w.nonneg ((c''.xA i0 : c''.A) : D.K₂)).lt_or_eq with h | h
    · exact h
    · rw [hxy, ← hwv, w.mul _ (hcR'.1 (hc''R' (c''.xA i0).2)) _ (hcR'.1 (hc''R' hyA)), ← h, zero_mul] at hx''pos
      exact absurd hx''pos (lt_irrefl _)
  have hltα : P.seminorm (((∏ l, c''.xA l ^ c''.C.α l : c''.A)) : D.K₂) < 1 := by
    rw [← hwv]; apply hlt
    rw [c''.pi R' hR''sp]; exact Submodule.subset_span rfl
  obtain ⟨j'', τ'', hIL⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one hX hAC hCy c'' P hAP hxi hltα
  exact ⟨c, c'', L, j'', τ'', hAle, hσ, hIL⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.TorsorBlowupChartConstruction
