import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

theorem isUnitIn_zpow {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x)
    (n : ℤ) : IsUnitIn R (x ^ n) := by
  refine ⟨zpow_mem_of_isUnitIn hx n, zpow_ne_zero _ hx.2.1, ?_⟩
  rw [← zpow_neg]
  exact zpow_mem_of_isUnitIn hx _

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
