import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.NonzeroWeight
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenNeighborhoods
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.UpwardClosedConjunction
section
open DirectSum
universe u
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.isUpwardClosed_and {K : Type u} [Field K] [Algebra k K] {Q1 Q2 : Subalgebra k K → Prop} (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsUpwardClosed Q1)
    (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsUpwardClosed Q2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsUpwardClosed (fun A => Q1 A ∧ Q2 A) :=
  fun A B h hA => ⟨h1 A B h hA.1, h2 A B h hA.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.UpwardClosedConjunction
