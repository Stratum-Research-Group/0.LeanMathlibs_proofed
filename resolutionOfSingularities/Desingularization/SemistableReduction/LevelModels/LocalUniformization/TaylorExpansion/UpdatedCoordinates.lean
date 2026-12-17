import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.TaylorExpansion.TaylorCoordinateCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
namespace UpdatedCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem coordinateScaleAt_inl {l : IntermediateField k Ω} (S : ValuationChart w l) (j : Fin S.r) (z : Ω) :
    coordinateScaleAt S (Sum.inl j) z = z := rfl

theorem xZeroAt_inr {l : IntermediateField k Ω} (S : ValuationChart w l) (j : Fin S.c ⊕ Fin S.s) (z : Ω) :
    xZeroAt S (Sum.inr j) z = S.x0 := rfl

end UpdatedCoordinates
end Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
