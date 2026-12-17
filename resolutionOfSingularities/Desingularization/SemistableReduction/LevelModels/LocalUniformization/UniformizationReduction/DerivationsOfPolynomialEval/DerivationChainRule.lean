import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.TaylorExpansion.TaylorCoordinateCharts
import Mathlib
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DerivationPolynomialEval
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem algebraMap_groundValuationRing_apply (a : groundValuationRing k w) : algebraMap (groundValuationRing k w) Ω a = algebraMap k Ω (a : k) := rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DerivationPolynomialEval
