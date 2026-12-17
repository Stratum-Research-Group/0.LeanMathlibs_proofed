import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FacetFunctionalComponent
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

theorem componentsEqChartFacets (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalDivisibilityGeneralization k) (hFP : FaceRadicalIsPrime k)
    (hK : KrullProperty k) (hCF : LogChartFaceIsUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) :
    ComponentsEqChartFacets k := by
  intro K _ _ X π₀ V A r c d e Q y W a₀ hGS h hAV R hR
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  have hA : ∀ ξ ∈ components V (pullback X π₀) R, ξ ∈ spec A := fun ξ hξ =>
    MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
  refine ⟨fun ξ hξ => ?_, fun φ hφ hφR => FacetFunctionals.exists_mem_components_ord_eq_of_isFacetFunctional hB hK hCF hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR φ hφ hφR,
    fun ξ₁ h₁ ξ₂ h₂ heq => ?_, fun a ha => FacetFunctionals.exists_sub_eq_of_ord_nonneg hVar hB hL hUnitExponentMemUnitFace hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR a ha⟩
  · obtain ⟨φ, hφ, hφu, hord⟩ := FacetFunctionals.exists_isFacetFunctional_ord_eq hUnitExponentMemUnitFace hCG hMonomialDivisorEqUnitMulMonomial h hπ (hA ξ hξ) hξ.2.2
    exact ⟨φ, hφ, fun a ha hu => hφu a ha (BoundaryComponents.isUnitIn_of_le hξ.2.1 hu), hord⟩
  · apply FacetFunctionals.eq_of_isUnitIn_laurentMonomial_iff hB hVar hL hFP hCG hMonomialDivisorEqUnitMulMonomial hGS h hAV hR h₁ h₂
    intro a ha
    have hiff : ∀ ξ ∈ components V (pullback X π₀) R,
        (IsUnitIn ξ (laurentMonomial e a) ↔ ord (pullback X π₀) ξ (laurentMonomial e a) = 0) := fun ξ hξ =>
      ⟨BoundaryValuations.ord_eq_zero_of_isUnitIn, BoundaryValuations.isUnitIn_of_ord_eq_zero hξ.2.2 (MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h (hA ξ hξ) (hπ ξ) ha)⟩
    rw [hiff ξ₁ h₁, hiff ξ₂ h₂, heq a]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
