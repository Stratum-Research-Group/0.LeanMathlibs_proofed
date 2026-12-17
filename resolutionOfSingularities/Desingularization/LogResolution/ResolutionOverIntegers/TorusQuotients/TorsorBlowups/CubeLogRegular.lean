import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorusGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

namespace ExtendedTorusGrading
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_mono {W W' : PointSpace k K} (J : IdealSheaf k K) (h : W ⊆ W') : normalizedBlowup W J ⊆ normalizedBlowup W' J := by
  rintro R' ⟨R, hR, rest⟩
  exact ⟨R, h hR, rest⟩

end ExtendedTorusGrading

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
