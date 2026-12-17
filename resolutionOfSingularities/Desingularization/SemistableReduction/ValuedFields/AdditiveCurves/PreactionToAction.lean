import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TensorDistance
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedChartWindows
universe u

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace AlgebraicApproximation

lemma norm_sub_le_max_three {P : Type u} [NormedField P] [IsUltrametricDist P] (a b c : P) :
    ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have h := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h

end AlgebraicApproximation
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
