import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartOfLifts
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts

theorem localUniformizationTransfer (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : LocalUniformization.LocalUniformizationTransfer k Ω w :=
  fun K hK hE => PositiveCharacteristic.SemistableChartLocalUniformization.hasLocalUniformizationMonomialDenominators_of_isEtaleSemistableChart (PositiveCharacteristic.AbhyankarInequality.affine_mem_completion k Ω w) (PositiveCharacteristic.AbhyankarInequality.inv_mem_of_not_mem_completion k Ω w) (PositiveCharacteristic.EtaleSemistableChart.exists_chart k Ω w) K hK hE

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
