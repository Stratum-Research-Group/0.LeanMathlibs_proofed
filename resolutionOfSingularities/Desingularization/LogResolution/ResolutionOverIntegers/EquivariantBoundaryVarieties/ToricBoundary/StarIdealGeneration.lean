import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogChartCombinatorialData
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {K : Type u} [Field K] {r : ℕ}

theorem laurentMonomial_eq_mul_sub (e : Fin r → Kˣ) (a g : Fin r → ℤ) : laurentMonomial e a = laurentMonomial e (a - g) * laurentMonomial e g := by
  rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, sub_add_cancel]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
