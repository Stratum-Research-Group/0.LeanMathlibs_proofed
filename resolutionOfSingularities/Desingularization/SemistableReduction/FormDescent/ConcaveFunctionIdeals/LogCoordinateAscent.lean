import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.PolytopeMonoidRestriction
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.TranscendenceDegreeFormField
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

theorem logCoordAscends : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordAscends.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ L R _ hV hP hI C' hm => exists_sameLogCoord_of_restrict L R hV hP hI (trdeg_formField_eq_trdeg_valuedField L) C' hm

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
