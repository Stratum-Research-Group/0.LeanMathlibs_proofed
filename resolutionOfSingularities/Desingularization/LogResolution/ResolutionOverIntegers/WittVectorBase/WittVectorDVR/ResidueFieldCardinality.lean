import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IsLargeResidueField (Λ : Type u) (V : PerfectCompleteValuation p O) : Prop :=
  Cardinal.aleph0 < Cardinal.mk (ResClasses V) ∧ Cardinal.mk Λ < Cardinal.mk (ResClasses V)

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
