import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}

noncomputable def restrictBasicOpen (c : BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) : BoundaryZariskiChart p π U :=
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval.localizationAwayChart c (Classical.choose (c.surj f))
    (by rw [Classical.choose_spec (c.surj f)]; exact hf) ∅ (fun _ _ _ i hi => absurd hi (Finset.notMem_empty i))

theorem restrictBasicOpen_dim (c : BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) : (restrictBasicOpen c f hf).n = c.n := rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
