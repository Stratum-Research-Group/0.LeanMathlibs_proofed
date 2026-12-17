import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationInduction
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
import Desingularization.SemistableReduction.TerminalPoints.MonomialChartUniformization
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.StatementDefinitionsSupplement

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPoints

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem hasMonomialChartUniformizationOfTrdegLE_of_embeddedLocalUniformization (hMS : _root_.Desingularization.SemistableReduction.TerminalPoints.ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.MonomializationOfTerminal k Ω w) (hA : _root_.Desingularization.SemistableReduction.TerminalPoints.ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.AbhyankarLocalMonomialization k Ω w)
    (hL : _root_.Desingularization.SemistableReduction.TerminalPoints.ForallAlgClosedValuedExtension k fun Ω _ _ w => LocalMonomialization.TerminalOfLocalUniformization k Ω w) (n : ℕ) (h : EmbeddedLocalUniformization k n) : HasMonomialChartUniformizationOfTrdegLE k n :=
  _root_.Desingularization.SemistableReduction.TerminalPoints.hasMonomialChartUniformizationOfTrdegLE_of_terminalPointsExist hMS hA n fun Ω _ _ _ w hw => hL Ω w hw n h

end Desingularization.SemistableReduction.TerminalPoints

