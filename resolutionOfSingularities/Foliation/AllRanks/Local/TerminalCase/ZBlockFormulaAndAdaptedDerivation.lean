import Foliation.AllRanks.Local.TerminalCase.AdaptedTerminalDerivation
import Foliation.AllRanks.Local.TerminalCase.IntegralityBeforeThickData
import Foliation.AllRanks.Local.TerminalCase.TerminalDerivationOnClosure

universe u

namespace Foliation.AllRanks.Local.TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem zBlockDerivFormula : Statement.ResidueChartAdmissible (k := k) (Ω := Ω) (E := E) :=
  zBlockDerivFormula_of_derivIdentification terminalDerivationOnAlgClosure (integral_before_thickData_of_deltaT_bounded terminalDerivationOnAlgClosure)

theorem terminalDerivation_adapted : Statement.ResidueFrameDerivInLattice (k := k) (Ω := Ω) (E := E) :=
  terminalDerivation_adapted_of_zBlockDerivFormula terminalDerivationOnAlgClosure zBlockDerivFormula

end Foliation.AllRanks.Local.TerminalCase
