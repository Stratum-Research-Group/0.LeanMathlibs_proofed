import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpans
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem le_of_mem_spec (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {L : Type u} [Field L] [Algebra k L] [FaithfulSMul k L]
    {A R : Subalgebra k L} (h : R ∈ spec A) : A ≤ R := (hB.spec_iff.1 h).2.1

theorem polynomialChart_isHomogeneous (hG : GradingProperties k) (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (G : TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) : G.IsHomogeneous (polynomialChart A v) := by
  apply isHomogeneous_adjoin hG G
  rintro f (⟨a, -, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨0, hK a⟩
  · exact ⟨_, hv i⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
