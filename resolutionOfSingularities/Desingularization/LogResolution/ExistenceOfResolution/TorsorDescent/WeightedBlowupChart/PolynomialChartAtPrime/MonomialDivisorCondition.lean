import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.NormalizedBlowupToricChart.ToricChartCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.MonomialDivisorCondition
open scoped BigOperators
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.DivisorOfMonomialEqUnitMulMonomial : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
  (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (l : ℕ) (v : Fin l → K'), AlgebraicIndependent K v →
  algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ≠ 0 →
  ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Algebra.adjoin k (((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') c.A : Subalgebra k K') : Set K') ∪ Set.range v)),
  algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R →
  ∀ m ∈ R, m ≠ 0 →
    (∃ N : ℕ, (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) * ∏ j, v j) ^ N / m ∈ R) →
    ∃ (a : Fin c.n → ℕ) (b : Fin l → ℕ) (u : K'), (∀ i, i ∉ c.C.xs → a i = 0) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u ∧
      m = u * (∏ i, algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K) ^ a i) * ∏ j, v j ^ b j

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.MonomialDivisorCondition
