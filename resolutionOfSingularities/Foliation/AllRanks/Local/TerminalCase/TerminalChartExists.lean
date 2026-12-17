import Foliation.AllRanks.Local.TerminalCase.TerminalChartEmptyBlock
import Foliation.AllRanks.Local.TerminalCase.ThickChartWithoutDenseBlock
import Foliation.AllRanks.Local.TerminalCase.LocalizingElementExists
import Foliation.AllRanks.Local.TerminalCase.FrameExpansionOfDerivation
import Foliation.AllRanks.Local.TerminalCase.TerminalDerivationOnClosure
import Foliation.AllRanks.Local.TerminalCase.BracketOfTerminalDerivations
import Foliation.AllRanks.Local.TerminalCase.IntegralElementsOfTerminalChart

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Statement TerminalCase

theorem terminalChartExists_of_existsScaledList {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (hList : ExistsScaledList (k := k) (Ω := Ω) (E := E)) : TerminalChartExists (k := k) (Ω := Ω) (E := E) :=
  terminalChartExists_of_inputs localizingElementExists frameExpansionOfTerminalDerivation bracketOfTerminalDerivations
    terminalDerivationOnAlgClosure hList terminalIntegralElementsMemIntegers
    (existsThickDataWithRulesEmptyBlock_of_l4_DjTSt terminalDerivationOnAlgClosure)

end Foliation.AllRanks.Local.TerminalCase
