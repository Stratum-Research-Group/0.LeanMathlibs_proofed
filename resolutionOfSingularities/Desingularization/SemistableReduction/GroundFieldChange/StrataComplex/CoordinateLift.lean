import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels

namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
universe u

theorem coordinateLift : LogCoordLiftsFromLevel.{u} :=
  fun _ _ _ _ _ _ _ _ _ L R _ hV hP hI C' hm => exists_sameLogCoord_of_restrict L R hV hP hI (trdeg_formField_eq_trdeg_valuedField L) C' hm

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
