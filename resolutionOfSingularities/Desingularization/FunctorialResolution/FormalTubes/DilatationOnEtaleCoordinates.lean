import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationConditions
import Desingularization.FunctorialResolution.FormalTubes.DilatationModel
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

theorem dilatationSmoothOnEtaleCoordinates : SmoothDilatationOfEtaleCoordinates.{u} := by
  intro R A _ _ _ t n r s x ht he
  exact smooth_dilatation_of_etale_map R A t n r s x ht he

end Desingularization.FunctorialResolution.FormalTubes
