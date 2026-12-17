import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousDataCondition
open scoped BigOperators
section
universe u
variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.ExistsHomogeneousDataAwayOfPrimeMemSpan : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K''] [Algebra k K'']
  [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ)
  (c f : K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f → ∀ H0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T E r f,
  (p : K'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn E (Set.range H0.x ∪ Set.range H0.y) →
  ∃ s : K', algebraMap K' K'' s ∈ E ∧ algebraMap K' K'' s ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn E (Set.range H0.x ∪ Set.range H0.y) ∧
    Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (algebraMap K' K'' s)) r f)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousDataCondition
