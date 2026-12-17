import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionCondition
open scoped BigOperators
section
universe u
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimLocalizationLeTrdegAddOne : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (p : ℕ) (A : Subalgebra k K)
  (m : Ideal A), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → m.IsMaximal → ((p : A) ∈ m) →
  ∃ n : ℕ, Algebra.trdeg k K = n ∧ ringKrullDim (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A m) ≤ ((n + 1 : ℕ) : WithBot ℕ∞)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.KrullDimensionCondition
