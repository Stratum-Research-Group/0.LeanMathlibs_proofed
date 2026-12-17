import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LineAdjoinUnitInverse
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

theorem mem_of_isIntegral_of_mem_spec_normalization {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
    {C R' : Subalgebra k K'} (hR' : R' ∈ spec (normalization C)) : ∀ x : K', IsIntegral R' x → x ∈ R' := by
  obtain ⟨P, hP, rfl⟩ := hR'
  exact NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hP
    (fun x hx => Algebra.subset_adjoin (RadiusTorsor.isIntegral_of_isIntegral_normalization hx))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
