import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.TaylorExpansion.ChartDescent
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

noncomputable def xZeroAt {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : ValuationChart w l) (i : S.CoordinateIndex) (z : Ω) : Ω :=
  Sum.elim (fun ii => algebraMap k Ω S.π / (z * ∏ j ∈ Finset.univ.erase ii, S.x j)) (fun _ => S.x0) i

def coordinateScaleAt {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {l : IntermediateField k Ω} (S : ValuationChart w l) (i : S.CoordinateIndex) (z : Ω) : Ω :=
  Sum.elim (fun _ => z) (fun _ => 1) i

end Desingularization.SemistableReduction.TerminalPresentations.ChartDescent
