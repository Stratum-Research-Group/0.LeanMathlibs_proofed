import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsFramedShiftOfCoordinateShift : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k], IsLargeExtension k Ω → ∀ (K : IntermediateField k Ω) (Ax : Desingularization.SemistableReduction.LevelSubrings.CoordinateShift K),
  ∃ A : FormalFlow K, (A.cap : ℝ) = Ax.cap ∧ A.τ = Ax.τ ∧ (A.Sg : Set Ω) = Ax.σ.R ∧ ((A.x0 : K) : Ω) = Ax.σ.x0 ∧ A.ϖ = Ax.σ.π ∧
    ∃ e : Fin Ax.σ.r ≃ Fin A.r, ∀ i, ((A.tt (A.bd (e i)) : K) : Ω) = Ax.σ.x i

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
