import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.TaylorExpansion.ChartDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartNotions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
open IntermediateField Polynomial
open scoped NNReal Cardinal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.RationalRankResidueTrdeg
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

variable {w : Valuation Ω ℝ≥0}

theorem restrictValuation_apply (K : IntermediateField k Ω) (a : K) : restrictValuation w K a = w (a : Ω) := rfl

end Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.RationalRankResidueTrdeg
