import Desingularization.SemistableReduction.TerminalPoints.MonomialChartUniformization
import Desingularization.SemistableReduction.AbhyankarInequality.ValuationsTrivialOnBase
import Desingularization.SemistableReduction.SameTranscendenceDegree.TrivialOnBaseMonomialization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPoints

theorem monomialChartUniformizationOfTerminalPoints : MonomialChartUniformizationOfTerminalPoints.{u} := fun k _ _ p _ _ n =>
  hasMonomialChartUniformizationOfTrdegLE_of_terminalPointsExist (fun _ _ _ _ _ hw => GoodCharts.LocalMonomialization.monomializationOfTerminal_of_isTrivialOnBase p hw) (fun _ _ _ _ _ hw => ImmediateExtensions.HenselizationPropositions.abhyankarLocalMonomialization_of_isTrivialOnBase p hw) n

end Desingularization.SemistableReduction.TerminalPoints
