import Desingularization.SemistableReduction.LogChartAlgebra.FacetFunctionalComponents
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

theorem componentsEqualChartFacets (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hL : LocalMonomialOrders k) (hFP : RadicalOfFaceComplementIsPrime k)
    (hK : KrullProperty k) (hCF : LogChartFaceGeneralization k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivUnitTimesMonomial : MonomialDivisorUnitTimesMonomial k) (hUnitExpMemUnitFaceGroup : UnitMonomialExponentMemUnitFaceGroup k) :
    ComponentsEqualChartFacets k := by
  intro K _ _ X π₀ V A r c d e Q y W a₀ hGS h hAV R hR
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, Desingularization.LogRegularModels.pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodModelOver hGS
  have hA : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ξ ∈ Desingularization.LogRegularModels.spec A := fun ξ hξ =>
    MonomialIdeals.mem_spec_of_le_of_mem_spec hB hVar hV hR hRV hξ.1 hξ.2.1
  refine ⟨fun ξ hξ => ?_, fun φ hφ hφR => FacetFunctionals.exists_mem_components_ord_eq_of_isFacetFunctional hB hK hCF hCG hMonomialDivUnitTimesMonomial hGS h hAV hR φ hφ hφR,
    fun ξ₁ h₁ ξ₂ h₂ heq => ?_, fun a ha => FacetFunctionals.exists_sub_eq_of_ord_nonneg hVar hB hL hUnitExpMemUnitFaceGroup hCG hMonomialDivUnitTimesMonomial hGS h hAV hR a ha⟩
  · obtain ⟨φ, hφ, hφu, hord⟩ := FacetFunctionals.exists_isFacetFunctional_eq_ord hUnitExpMemUnitFaceGroup hCG hMonomialDivUnitTimesMonomial h hπ (hA ξ hξ) hξ.2.2
    exact ⟨φ, hφ, fun a ha hu => hφu a ha (MonomialGenerators.isUnit_of_le hξ.2.1 hu), hord⟩
  · apply FacetFunctionals.components_eq_of_isU_iff hB hVar hL hFP hCG hMonomialDivUnitTimesMonomial hGS h hAV hR h₁ h₂
    intro a ha
    have hiff : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R,
        (Desingularization.LogRegularModels.IsUnitIn ξ (laurentMonomial e a) ↔ ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a) = 0) := fun ξ hξ =>
      ⟨BoundaryComponents.ord_eq_zero_of_isU, BoundaryComponents.isU_of_ord_eq_zero hξ.2.2 (MonomialIdeals.laurentMonomial_mem_monomials_of_isEtaleLogChart h (hA ξ hξ) (hπ ξ) ha)⟩
    rw [hiff ξ₁ h₁, hiff ξ₂ h₂, heq a]

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
