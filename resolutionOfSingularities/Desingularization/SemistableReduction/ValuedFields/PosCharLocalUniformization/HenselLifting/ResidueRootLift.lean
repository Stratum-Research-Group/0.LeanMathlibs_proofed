import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.HenselLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.OrthogonalReduction
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction

theorem reduction_eq_of_lift (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    LocalUniformizationReduction.IsReductionToLocalUniformization p w C :=
  reduction_eq_of_lift_of_integral (LocalUniformizationReduction.exists_reduction_integers p w C)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
