import Desingularization.SemistableReduction.TerminalPoints.MonomialChartUniformization
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationsTrivialOnBase
import Desingularization.SemistableReduction.SameTranscendenceDegree.TrivialOnBaseMonomialization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlasSupplement
import Desingularization.SemistableReduction.TerminalPoints.MonomialChartUniformizationSupplement
import Desingularization.SemistableReduction.TerminalPoints.LocalUniformizationImpliesResolution

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPoints

theorem valuedFunctionFieldsOfTrdegLE_of_fieldHyp : ValuedFunctionFieldsOfTrdegLE_of_fieldHyp.{u} := fun k _ _ p _ _ n =>
  hasMonomialChartUniformizationOfTrdegLE_of_embeddedLocalUniformization (fun _ _ _ _ _ hw => GoodCharts.LocalMonomialization.monomializationOfTerminal_of_isTrivialOnBase p hw) (fun _ _ _ _ _ hw => ImmediateExtensions.HenselizationPropositions.abhyankarLocalMonomialization_of_isTrivialOnBase p hw)
    (fun _ _ _ _ _ hw => Charts.TrivialOnBase.terminalOfLocalUniformization_of_isTrivialOnBase hw) n

end Desingularization.SemistableReduction.TerminalPoints

