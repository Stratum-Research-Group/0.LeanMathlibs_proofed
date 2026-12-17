import Desingularization.CompleteValuedFields.DividedDifference
import Desingularization.CompleteValuedFields.SeparableZerosDefs

namespace Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates
open IsUltrametricDist

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma norm_sub_le_max (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max a (-b)

end Desingularization.NonarchimedeanAnalysis.DividedDifferenceEstimates
