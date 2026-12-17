import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldFoundations
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem smooth_descends_along_fieldExtension : SmoothDescendsAlongFieldExtension.{u} := by
  intro k K A _ _ _ _ _ _ h
  have : Module.FaithfullyFlat k K := inferInstance
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

end Desingularization.SemistableReduction.LevelIdeals
