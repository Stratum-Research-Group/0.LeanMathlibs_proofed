import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

structure LevelDescentHypotheses : Prop where
  key : QuotientPowUniformizerEqForm.{u}
  split : IntegersSplitOverLevelIntegers.{u}
  ld : LinearIndepOverFieldFormOfLevelField.{u}
  nid : IsMaximalIdealOfLocalForm.{u}

end Desingularization.SemistableReduction.LevelIdeals
