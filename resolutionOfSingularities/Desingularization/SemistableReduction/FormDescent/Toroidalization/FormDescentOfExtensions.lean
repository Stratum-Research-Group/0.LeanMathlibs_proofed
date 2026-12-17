import Desingularization.SemistableReduction.FormDescent.Toroidalization.FormDescentHypothesis
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormDescent
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.GroundProperties
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem formDescentOfModels_of_formDescentProperties (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : Desingularization.SemistableReduction.LevelIdeals.HasFormDescentProperties.{u} :=
  fun p _ kk _ _ _ g _ rft => h p kk g rft

theorem formDescentOfExtensions_of_formDescentProperties (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : Desingularization.SemistableReduction.LevelIdeals.EqualCharacteristicGroundProperty.{u} :=
  fun p _ kk _ _ _ g _ rft => h p kk g rft

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
