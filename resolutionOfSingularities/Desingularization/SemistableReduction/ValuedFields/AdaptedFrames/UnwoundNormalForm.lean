import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DigitSum
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DigitDecomposition
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

theorem exists_normal_form {p : ℕ} : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.unwinding.{u} p := by
  intro E _ _ _ N G hG
  exact LinearIndependenceModulo.sum_eq_sum_over_digits p G hG

theorem exists_normal_form_over_field {p : ℕ} : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.unwindingFun.{u} p := by
  intro E _ _ _ N ψ hψ hψ0
  exact LinearIndependenceModulo.eq_sum_of_digit_decomposition p ψ hψ hψ0

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
