import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DominatedPointUniqueness
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem formModelPoints : FormModelVerticalPointsBijective.{u} := by
  intro kk _ g K _ _ X L s _
  refine ⟨fun R hR hV => s.isPointDefinedOverForm_of_isVertical R hR hV, fun S hS hpis => ?_⟩
  obtain ⟨R, hR, rfl⟩ := s.loc S hS
  exact ⟨R, hR, L.isVertical_of_dominates_restrictSubalgebra R (L.restrictSubalgebra R) hpis ⟨le_rfl, subset_rfl⟩, rfl⟩

end Desingularization.SemistableReduction.LevelIdeals
