import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem le_normalization (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (B : Subalgebra k L) : B ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B := by
  intro x hx
  apply Algebra.subset_adjoin
  exact hB.normal_val.mpr fun _ _ hBO => hBO hx

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
