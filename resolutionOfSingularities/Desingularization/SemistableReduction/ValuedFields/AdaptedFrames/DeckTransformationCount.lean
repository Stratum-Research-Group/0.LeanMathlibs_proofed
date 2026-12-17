import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ClosedOrbits
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnwoundMatrixGroup
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckCardinality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionExtension
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem curveActionData_of_groupAction : curveActionDataOfGroupAction k p :=
  exists_integral_approximation (count_nonneg k p) exists_representation (isUnwound_matrixGroup p exists_normal_form) HullDynamics.unitSeries_eq HullDynamics.exists_taylorExpansion

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
