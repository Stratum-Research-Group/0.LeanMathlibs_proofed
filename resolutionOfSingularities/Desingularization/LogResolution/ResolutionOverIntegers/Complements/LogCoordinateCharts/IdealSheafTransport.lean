import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RingEquivLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
universe u

namespace SubalgebraTransport
variable {Λ : Type u} [CommRing Λ]

theorem isBlowupModel_normalizedBlowup (hM : ModelProperties Λ) {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : EquivariantBoundaryVariety Λ K 0) :
    F.IsBlowupModel (normalizedBlowup F.X F.π) :=
  hM.isModel_blowup (hM.self F).1 (hM.self F).2

end SubalgebraTransport

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
