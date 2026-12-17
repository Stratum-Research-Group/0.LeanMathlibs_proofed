import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem isLocalSubalgebra_and_exists_dominates_of_mem_normalizedBlowup (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) {R' : Subalgebra k K'}
    (h : R' ∈ normalizedBlowup Vp (weightIdealProduct F'.G r)) : IsLocalSubalgebra R' ∧ ∃ R₀ ∈ F'.X, Dominates R' R₀ := by
  obtain ⟨R, hR, -, -, -, A, -, hR'A, hdom⟩ := h
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_isOpenSubspace H.2.2.2.2.2.2.2.1 H.2.2.2.2.2.2.2.2.1 hR
  exact ⟨(hB.spec_iff.1 hR'A).1, R₀, hR₀, CoherentIdeal.dominates_trans hdom hd⟩

theorem exists_mem_dominates_comapBase_of_dominates (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) {R' R₀ : Subalgebra k K'}
    (hR₀ : R₀ ∈ F'.X) (hd : Dominates R' R₀) : ∃ R₃ ∈ V', Dominates (comapBase (K := K) R') R₃ := by
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA, -, -, -⟩ := exists_radiusTorsorChart_isUnitIn H.2.2.2.2.2.2.1 hR₀
  obtain ⟨R₃, hR₃A, hd₃⟩ := exists_dominates_comapBase_of_mem_spec hB hRA
  exact ⟨R₃, hRadiusTorsorChartData.2.2.1 hR₃A, CoherentIdeal.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd) hd₃⟩

theorem normalizedBlowup_isNormalVariety_isCoveredByHomogeneousCharts (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hN : NormalizedBlowupIsVariety k)
    (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) :
    IsNormalVariety (normalizedBlowup Vp (weightIdealProduct F'.G r)) ∧ IsOpenSubspace (normalizedBlowup Vp (weightIdealProduct F'.G r)) (normalizedBlowup Vp (weightIdealProduct F'.G r)) ∧
      (normalizedBlowup Vp (weightIdealProduct F'.G r)).Nonempty ∧ F'.G.IsCoveredByHomogeneousCharts (normalizedBlowup Vp (weightIdealProduct F'.G r)) := by
  have hc := weightIdealProduct_isCoherentIdeal_isHomogeneousIdeal hB hV hG hI H
  obtain ⟨-, -, -, -, -, -, -, hWp, hVp, hne, hinv⟩ := H
  have hVv := hV.openVar K' Vp Wp (hM.var hWp).1 hVp hne
  obtain ⟨hv, hi, -⟩ := hN K' (j + 1) F' Vp (weightIdealProduct F'.G r) hVv hinv hc.1 hc.2
  exact ⟨hv, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm.isOpenSubspace_self hV hv, ⟨⊤, hV.top hv⟩, hi⟩

theorem exists_pullback_boundaryIdeal_eq_spanIn_singleton (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hI : IdealSheafProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp)
    (hsnc : ∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) :
    ∀ R' ∈ normalizedBlowup Vp (weightIdealProduct F'.G r), ∃ g, pullback F'.X F'.π R' = spanIn R' {g} := by
  intro R' hR'
  obtain ⟨R, hR, -, -, -, A, -, hR'A, hdom⟩ := hR'
  have hlocR' : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'A).1
  obtain ⟨J, -, hWeq⟩ := H.2.2.2.2.2.2.2.1
  have hRW : R ∈ Wp := H.2.2.2.2.2.2.2.2.1.1 hR
  rw [hWeq] at hRW
  obtain ⟨R₀, hR₀, -, -, -, B, -, hRB, hd₀⟩ := hRW
  have hlocR : IsLocalSubalgebra R := (hB.spec_iff.mp hRB).1
  exact RatioLevelIdeal.isPrincipalAt_pullback_of_dominates hI F'.var hR₀ hlocR hlocR' hd₀ hdom (hsnc R hR).2

theorem pullToExtension_pullback_eq_pullback_boundaryIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hM : ModelProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp)
    {R' R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra R') (hR₀ : R₀ ∈ F'.X) (hd : Dominates R' R₀) :
    pullToExtension V' (pullback F.X F.π) R' = pullback F'.X F'.π R' := by
  have hTO := H.2.2.2.2.2.2.1
  have hV'v := isNormalVariety_of_torsorDescentHypotheses hV hM H
  have hlD : IsLocalSubalgebra (comapBase (K := K) R') := CubeExtension.isLocalSubalgebra_comapBase hl
  unfold pullToExtension pullback spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨g, ⟨R₂, hR₂, hd₂, hg⟩, rfl⟩
    obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA, -, -, -⟩ := exists_radiusTorsorChart_isUnitIn hTO hR₀
    obtain ⟨R₃, hR₃A, hd₃⟩ := exists_dominates_comapBase_of_mem_spec hB hRA
    have hd₃' := CoherentIdeal.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd) hd₃
    have he : R₂ = R₃ := hV.dom_eq hV'v hR₂ (hRadiusTorsorChartData.2.2.1 hR₃A) hlD hd₂ hd₃'
    subst he
    apply Submodule.subset_span
    refine ⟨R₀, hR₀, hd, ?_⟩
    rw [hTO.2.2.2.1 R₀ hR₀]
    exact WeightIdealPullback.algebraMap_mem_pullToExtension (hRadiusTorsorChartData.2.2.1 hR₃A) hd₃ hg
  · rw [Submodule.span_le]
    rintro x ⟨R₁, hR₁, hd₁, hx⟩
    rw [hTO.2.2.2.1 R₁ hR₁] at hx
    apply WeightIdealPullback.mem_spanIn_of_le hd₁.1
    change x ∈ Submodule.span R₁ _ at hx
    refine (Submodule.span_mono ?_ : Submodule.span R₁ _ ≤ Submodule.span R₁ _) hx
    rintro _ ⟨g, ⟨R₂, hR₂, hd₂, hg⟩, rfl⟩
    exact ⟨g, ⟨R₂, hR₂, CoherentIdeal.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₁) hd₂, hg⟩, rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
