import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem stabilizingGaussExtensionExists_of_forall_corank {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (h : ∀ c, StabilizingGaussExtensionExistsAtCorank k Ω c) : StabilizingGaussExtensionExists k Ω := by
  intro p _ _ _ _ _ hB K₀ j T hE hA hMonomialLocalUniformization hV hF
  exact h (corank (adjoinParams K₀ T)) p hB K₀ j T hE hA hMonomialLocalUniformization hV hF rfl

theorem stabilizingGaussExtensionExistsAtCorank_of_zero_of_succ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hb : StabilizingGaussExtensionCorankZero k Ω) (hs : StabilizingGaussExtensionCorankSucc k Ω) : ∀ c, StabilizingGaussExtensionExistsAtCorank k Ω c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases c with _ | c
    · exact hb
    · exact hs c fun c' hc' => ih c' (Nat.lt_succ_of_le hc')

theorem stabilizingGaussExtensionExistsAtCorank_hahnField (hb : StabilizingGaussExtensionCorankZeroForHahnGround.{u}) (hs : StabilizingGaussExtensionCorankSuccForHahnGround.{u}) :
    Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ∀ c, StabilizingGaussExtensionExistsAtCorank gr.Eb (AbsorbingWords.RealHahnSeriesField κ) c := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  exact stabilizingGaussExtensionExistsAtCorank_of_zero_of_succ (hb kk gr κ p hrk hH) (hs kk gr κ p hrk hH)

theorem stabilizingGaussExtensionExists_hahnField (hb : StabilizingGaussExtensionCorankZeroForHahnGround.{u}) (hs : StabilizingGaussExtensionCorankSuccForHahnGround.{u}) :
    Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => StabilizingGaussExtensionExists gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  exact stabilizingGaussExtensionExists_of_forall_corank (stabilizingGaussExtensionExistsAtCorank_hahnField hb hs kk gr κ p hrk hH)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
