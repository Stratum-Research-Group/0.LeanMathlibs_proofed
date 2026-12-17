import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrobeniusFiniteResolutionHypotheses.PowerSeriesBaseBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MonomialBoundedness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelLifting.MonomialHullNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalFamilyNormSphere
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableModelGoodNearStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomiallyBoundedLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {R2 R1 R0 : Subalgebra k K} (h21 : Dominates R2 R1) (h10 : Dominates R1 R0) :
    Dominates R2 R0 := ⟨le_trans h10.1 h21.1, fun _ hf => h21.2 (h10.2 hf)⟩

theorem pullback_subset_of_dominates (X : PointSpace k K) (I : IdealSheaf k K) {R1 R2 : Subalgebra k K} (hd : Dominates R2 R1) :
    pullback X I R1 ⊆ pullback X I R2 := by
  intro x hx
  unfold pullback spanIn at hx ⊢
  refine Submodule.span_induction (p := fun x _ => x ∈ (Submodule.span R2
    {f | ∃ R ∈ X, Dominates R2 R ∧ f ∈ I R} : Set K)) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨R, hR, hdR, hy⟩
    exact Submodule.subset_span ⟨R, hR, dominates_trans hd hdR, hy⟩
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    have : (r • a : K) = (⟨(r : K), hd.1 r.2⟩ : R2) • a := by
      simp [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem isPrincipalAt_pullback_of_isBlowupModel (hM : ModelProperties k) (hP : ValuativePointProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K}
    (hI : ∀ R ∈ F.X, IsPrincipalAt I R) {W : PointSpace k K} (hW : F.IsBlowupModel W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsPrincipalAt (pullback F.X I) R := by
  obtain ⟨R0, h0, hd⟩ := exists_dominates_mem_space_of_isBlowupModel hM hW hR
  obtain ⟨g, hg⟩ := hI R0 h0
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · unfold pullback
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨R0', h0', hd', hf⟩
    have := eq_of_dominates_of_isBlowupModel hM hP hW hR R0' h0' R0 h0 hd' hd
    subst this
    rw [hg] at hf
    exact spanIn_subset_spanIn_of_le hd.1 hf
  · apply spanIn_subset_spanIn_of_subset
    rw [Set.singleton_subset_iff]
    exact subset_spanIn ⟨R0, h0, hd, hg ▸ subset_spanIn (Set.mem_singleton g)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness

universe u

section
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem exists_stableModel_snc_mutually_isMonomiallyBoundedAt {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F p.parameters) (hπ : ∀ R ∈ F.X, IsPrincipalAt F.π R) (s₁ : StableModel F)
    (hs : ∀ w : NormSphere F, IsMonomiallyBoundedAt s₁ (fun R => (R : Set K)) w) :
    ∃ t : StableModel F, (∀ R ∈ normalizedBlowup F.X t.1, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) ∧ ∀ w : NormSphere F, IsMonomiallyBoundedAt s₁ t.1 w ∧ IsMonomiallyBoundedAt t s₁.1 w := by
  have hM : ModelProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p
  have hP : ValuativePointProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.valuativePointProperties p
  have : Fact (NormalizationFinite (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) := ⟨Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizationFinite p⟩
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s₁.1) := ⟨s₁.1, s₁.2, rfl⟩
  obtain ⟨hWsV, hWsI, -, -, -, -⟩ := hM.var hWs
  have hgood := isLogRegular_pullback_of_isMonomiallyBoundedAt hM hP hs
  obtain ⟨m, hmI, hmM, hmS, -, hmInv⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FrobeniusFiniteReduction.toricResolutionOfPrincipalBoundary_powerSeriesBaseRing p K 0 F hsc _ _ hWs (isOpenSubspace_self hWsV)
    (fun R hR => ⟨hgood R hR, exists_pullback_eq_spanIn_singleton hM hP hπ hWs hR⟩)
  have hQm : F.IsAdmissibleIdeal (normalizedBlowup F.X s₁.1) m := ⟨hmI, hmInv hWsI, isCosupportedIn_of_isMonomialIdealAt hWsV hmI hmM⟩
  obtain ⟨t, d, hpull, hnbl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.exists_stableModel_blowup_of_isAdmissibleIdeal s₁ hQm
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWtV, -, -, -, -, -⟩ := hM.var hWt
  have hS : ∀ R ∈ normalizedBlowup F.X t.1, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := fun R hR => hmS R (hnbl ▸ hR)
  refine ⟨t, hS, fun w => ⟨?_, ?_⟩⟩
  · obtain ⟨R, hRg, hc, -⟩ := hs w
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.isSeen_of_pullback_eq_idealMul_monomial hmI hpull hRg.1 hRg.2 hc (hmM R hRg.1)
  · obtain ⟨R', ⟨hR', hc'⟩, -⟩ := hM.centre hWt w.2.1
    have hR'1 : R' ∈ normalizedBlowup (normalizedBlowup F.X s₁.1) m := hnbl ▸ hR'
    obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := hR'1
    obtain ⟨g, hg⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p).var F.var s₁.2.1).2.2.1 R1 hR1
    have hg' : pullback F.X s₁.1 R' = spanIn R' {g} := by
      apply Set.Subset.antisymm
      · refine le_trans (pullback_subset_spanIn_pullback (I := s₁.1) (eq_of_dominates_of_isBlowupModel hM hP hWt hR') hd (exists_dominates_mem_space_of_isBlowupModel hM hWs hR1)) ?_
        rw [hg]
        exact spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le hd.1)
      · show spanIn R' {g} ⊆ spanIn R' _
        exact spanIn_subset_spanIn_of_subset (Set.singleton_subset_iff.2
          (pullback_subset_of_dominates _ _ hd (hg ▸ subset_spanIn (Set.mem_singleton g))))
    have hQs := hM.pullbackIdealQuasiCoherent K 0 F _ _ s₁.1 hWt (isOpenSubspace_self hWtV) s₁.2
    have hgM := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators.mem_boundaryMonoid_of_eq_spanIn_singleton hWtV hQs.1 hQs.2.2 hR' hg'
    obtain ⟨C, -⟩ := (hS R' hR').1
    exact EmptyNormSphere.isMonomiallyBoundedAt_of_pullback_eq_spanIn F t s₁.1 (fun R0 h0 => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.subset_of_isCoherentIdeal F.var s₁.2.1 h0) w ⟨hR', ⟨C⟩⟩ hc' hg'
      hgM.2.1 hgM.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StableModelExtension
