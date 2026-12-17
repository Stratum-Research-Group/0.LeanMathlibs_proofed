import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

def ExistsChartShiftFixingParams : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (jT : ℕ) (T : Fin jT → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), K = adjoinParams K₀ T → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K →
  IsFull (normValuation _) K → HasPositiveCorank (normValuation _) K →
  ∃ (C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin C.c), ∀ (P Q : K →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ) (b : AbsorbingWords.RealHahnSeriesField κ),
    PreservesValuation (normValuation _) P → ‖b‖ < 1 → IsCoordShift C j P b Q → HasSameLeadingTerms P Q → ∀ i (f : K), (f : AbsorbingWords.RealHahnSeriesField κ) = T i →
      Q f = P f

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
