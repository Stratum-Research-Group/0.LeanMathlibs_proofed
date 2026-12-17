import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SeriesPoleDivisibility : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (L : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) L) (N : ℕ) (a : Fin N → Ω) (j : Fin N), IsGaussTuple (normValuation Ω) L.val a 1 →
  ∀ z : Ω, z ∈ C.R → ‖z‖ < 1 → C.IsGroundMaximalIdealMultiple z → ∀ (d : ℕ → Ω) (s μ : Ω), (∀ e, d e ∈ C.R) → C.IsMonomial μ → μ ∈ C.R →
  HasSum (fun e => d e * (z * a j) ^ e) s →
  (∀ E, (s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E ∈
    localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) →
  s / μ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) → ∀ e, z ^ e * d e / μ ∈ C.R
end

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
