import Desingularization.SemistableReduction.ResidueCharP.GroundFields.IntegralIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem integersSplitOverLevelIntegersOverSubfield : Desingularization.SemistableReduction.LevelIdeals.IntegersSplitOverLevelIntegersOverSubfield.{u} :=
  fun _ _ g _ L n c hc => Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure.exists_linearIndependent_integral_decomposition g.vE L.E n c hc

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
