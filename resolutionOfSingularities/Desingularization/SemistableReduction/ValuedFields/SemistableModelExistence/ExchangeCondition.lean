import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.AffineChange
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ExchangeData
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ExchangeCondition
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem exchangeCondition_semistableReduction {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hH : ValuedFieldExtensions.MultivariateHenselLemma k Ω w) (_hS : HasSeparableJacobian k Ω) (hF : HasFarPrimitiveElement k Ω w) :
    ExchangeCondition k Ω w :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange.exchangeCondition_of_separable hw hH hF

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
