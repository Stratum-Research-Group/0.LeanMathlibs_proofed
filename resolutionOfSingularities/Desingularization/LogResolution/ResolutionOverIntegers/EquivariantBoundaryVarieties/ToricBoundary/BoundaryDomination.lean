import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SeenMonomially
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizationAndRadical
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BlowupCenterIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ConstantOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MinimalMonomialSupport
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ContractionSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.RadicalsAndNormalization Set
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_of_isPrincipalAt_pullback (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    {w : LocalSeminorm k K} (hw : w ∈ F.normSphere)
    {Rs R' : Subalgebra k K} (hRs : Rs ∈ normalizedBlowup F.X s) (hcs : w.IsCentredAt Rs)
    {W' : PointSpace k K} (hW' : IsNormalVariety W') (hR'W : R' ∈ W')
    {R1' : Subalgebra k K} (hR1' : R1' ∈ F.X) (hd' : Dominates R' R1')
    (hc' : w.IsCentredAt R') (hpr : IsPrincipalAt (pullback F.X s) R') : Dominates R' Rs := by
  obtain ⟨R1, hR1, jj, hj, hj0, A, hA, ⟨p, hp, hRsp⟩, hds⟩ := hRs
  subst hRsp
  have hc1 : w.IsCentredAt R1 := EmptyNormSphere.isCentredAt_of_dominates hcs hds
  have h11 : R1' = R1 := hP.cen_uniq F.var hR1' hR1 (EmptyNormSphere.isCentredAt_of_dominates hc' hd') hc1
  subst h11
  have hsub : ∀ R0 ∈ F.X, s R0 ⊆ R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.subset_of_isCoherentIdeal F hs.1
  have hALoc : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hqA : ∀ f ∈ s R1', f / jj ∈ A := by
    intro f hf
    rw [hA]
    exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hjR : jj ∈ localizationAt A p := hds.1 (hsub R1' hR1' hj)
  have hvR : ∀ f ∈ s R1', w.v f ≤ w.v jj := by
    intro f hf
    have hq := hALoc (hqA f hf)
    have e : f = f / jj * jj := by rw [div_mul_cancel₀ _ hj0]
    rw [e, w.mul _ (hcs.1 hq) _ (hcs.1 hjR)]
    have := (hcs.2 _ hq).1
    nlinarith [w.nonneg jj, w.nonneg (f / jj)]
  have hjpos : 0 < w.v jj := by
    by_contra hne
    push Not at hne
    have h0 : idealNorm F.X s w ≤ 0 := by
      refine Real.sSup_le (fun t ht => ?_) le_rfl
      obtain ⟨R0, hR0, hc0, f, hf, rfl⟩ := ht
      obtain rfl := hP.cen_uniq F.var hR0 hR1' hc0 hc1
      exact le_trans (hvR f hf) hne
    exact absurd h0 (not_le.2 (idealNorm_pos_of_isAdmissibleIdeal hM F hs hw))
  obtain ⟨g, hg⟩ := hpr
  have hpull : ∀ f ∈ s R1', ∃ a : R', (a : K) * g = f := by
    intro f hf
    have := NormSphereGermAxioms.mem_pullback_of_dominates (X := F.X) hR1' hd' hf
    rw [hg] at this
    exact mem_spanIn_singleton_iff.1 this
  obtain ⟨b, hb⟩ := hpull jj hj
  have hgpull : g ∈ pullback F.X s R' := by rw [hg]; exact Submodule.subset_span rfl
  have hS : {f | ∃ R ∈ F.X, Dominates R' R ∧ f ∈ s R} ⊆ (R' : Set K) := by
    rintro f ⟨R0, hR0, hd0, hf⟩; exact hd0.1 (hsub R0 hR0 hf)
  have hvg := EmptyNormSphere.toFun_le_and_mem_of_mem_spanIn hc' hS (w.nonneg jj) (by
    rintro f ⟨R0, hR0, hd0, hf⟩
    obtain rfl := hP.cen_uniq F.var hR0 hR1' (EmptyNormSphere.isCentredAt_of_dominates hc' hd0) hc1
    exact hvR f hf) hgpull
  have hvb : w.v b = 1 := by
    have e : w.v jj = w.v b * w.v g := by rw [← hb, w.mul _ (hc'.1 b.2) _ (hc'.1 hvg.2)]
    have h1 := (hc'.2 b b.2).1
    have : 1 ≤ w.v b := by
      by_contra hlt
      push Not at hlt
      have : w.v b * w.v g < w.v jj := by
        calc w.v b * w.v g ≤ w.v b * w.v jj := mul_le_mul_of_nonneg_left hvg.1 (w.nonneg b)
          _ < 1 * w.v jj := mul_lt_mul_of_pos_right hlt hjpos
          _ = w.v jj := one_mul _
      linarith
    linarith
  have hbU : IsUnitIn R' b := (toFun_eq_one_iff_isUnitIn hc' b.2).1 hvb
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hj0 hb.symm
  have hratio : ∀ f ∈ s R1', f / jj ∈ R' := by
    intro f hf
    obtain ⟨a, ha⟩ := hpull f hf
    rw [← ha, ← hb, mul_div_mul_right _ _ hg0, div_eq_mul_inv]
    exact R'.mul_mem a.2 hbU.2.2
  have hAle : A ≤ R' := by
    rw [hA]
    refine normalization_le (Algebra.adjoin_le ?_) (mem_of_isIntegral_of_isNormalVariety hW' hR'W)
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd'.1 hx
    · exact hratio f hf
  have hle : localizationAt A p ≤ R' := by
    unfold localizationAt
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨c, hc, rfl⟩)
    · exact hAle hx
    · have hcU := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hc
      have hv1 : w.v c = 1 := (toFun_eq_one_iff_isUnitIn hcs hcU.1).2 hcU
      exact ((toFun_eq_one_iff_isUnitIn hc' (hAle c.2)).1 hv1).2.2
  refine ⟨hle, ?_⟩
  rintro f ⟨hf, hnu⟩
  have hlt : w.v f < 1 := ((hcs.2 f hf).2).2 hnu
  exact ⟨hle hf, ((hc'.2 f (hle hf)).2).1 hlt⟩

theorem mem_boundaryMonoid_of_dominates (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} {Rs R' R1 : Subalgebra k K}
    (hc' : w.IsCentredAt R') (hR1 : R1 ∈ F.X) (hds : Dominates Rs R1) (hcs : w.IsCentredAt Rs) (hd : Dominates R' Rs)
    {m : K} (hm : m ∈ boundaryMonoid (pullback F.X F.π) Rs) : m ∈ boundaryMonoid (pullback F.X F.π) R' := by
  refine ⟨hd.1 hm.1, hm.2.1, ?_⟩
  show spanIn R' _ ⊆ _
  refine spanIn_subset_radicalIn (hd.1 hm.1) ?_
  rintro f ⟨R0, hR0, hd0, hf⟩
  obtain rfl := hP.cen_uniq F.var hR0 hR1 (EmptyNormSphere.isCentredAt_of_dominates hc' hd0) (EmptyNormSphere.isCentredAt_of_dominates hcs hds)
  exact radicalIn_mono hd.1 (hm.2.2 (NormSphereGermAxioms.mem_pullback_of_dominates hR0 hds hf))

theorem pullback_subset_spanIn_of_dominates (hP : ValuativePointProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {w : LocalSeminorm k K} {Rs R' R1 : Subalgebra k K}
    (hc' : w.IsCentredAt R') (hR1 : R1 ∈ F.X) (hds : Dominates Rs R1) (hcs : w.IsCentredAt Rs) (hd : Dominates R' Rs)
    {J : IdealSheaf k K} {T : Set K} (hcov : pullback F.X J Rs ⊆ spanIn Rs T) : pullback F.X J R' ⊆ spanIn R' T := by
  refine NormSphereGermAxioms.spanIn_subset_spanIn_of_le le_rfl ?_
  rintro f ⟨R0, hR0, hd0, hf⟩
  obtain rfl := hP.cen_uniq F.var hR0 hR1 (EmptyNormSphere.isCentredAt_of_dominates hc' hd0) (EmptyNormSphere.isCentredAt_of_dominates hcs hds)
  exact NormSphereGermAxioms.spanIn_subset_spanIn_of_le hd.1 (fun y hy => Submodule.subset_span hy) (hcov (NormSphereGermAxioms.mem_pullback_of_dominates hR0 hds hf))
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialVisibility
