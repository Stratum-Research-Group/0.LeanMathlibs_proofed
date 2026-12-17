import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanIntersection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomialGenerators
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem natCast_mem_pullback {X : PointSpace k K} {π₀ : IdealSheaf k K} {p : ℕ} (hpπ : ∀ R ∈ X, (p : K) ∈ π₀ R) {R : Subalgebra k K}
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) : (p : K) ∈ pullback X π₀ R :=
  Submodule.subset_span ⟨R₀, hR₀, hd, hpπ R₀ hR₀⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
