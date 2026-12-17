import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InvarianceAxiom
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PreactionToAction
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AlgebraicApproximation

theorem invariantUnderInversion {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω] [IsAlgClosed Ω]
      (w : Valuation Ω ℝ≥0), ValuedFieldExtensions.trivialValuation (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω w → LocalUniformization.LocalUniformizationOfAlgebraic (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω w p)
    (hU : universalExtension.{u}) : InvariantUnderInversion k p :=
  invariantUnderInversion_of_isAlgClosed hA1 hU

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
