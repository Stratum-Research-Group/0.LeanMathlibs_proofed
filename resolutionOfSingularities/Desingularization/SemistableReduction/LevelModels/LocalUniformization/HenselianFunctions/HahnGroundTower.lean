import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FirstChartOfTower
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowerOverChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamiliesOverValuedGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem existsTowerForHahnGround_of_existsPushTowerOverChart (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) (hT : ExistsThetaLetterOverValuedGround.{u})
    (hK : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => ExistsPushTowerOverChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) : ExistsTowerForHahnGround.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hinf hH K hV hExistsLocalUniformization hF hPC N a ha n FF hG t₀ j₀ sd nA ℓA hℓA A hA S₁ hS₁ ρ₀ hρ₀ D hD
  obtain ⟨hB, hcomp⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  have : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  obtain ⟨e, Θ, Θi, ⟨hTH⟩, hfix⟩ := EventuallyOnCharts.exists_thetaPushProperties_of_isHahnEmbedding hT p hinf hH K hV a ha FF hG t₀ j₀ sd
  exact ChartTower.exists_firstChart_chartTower p hB (hK kk gr κ p hinf hH) (existsGradedTrivialExtension_realHahnSeriesField hHahnFieldIsLargeAndComplete kk gr κ p hinf hH) (memLocalHenselizationEventually_realHahnSeriesField hHahnFieldIsLargeAndComplete kk gr κ p hinf hH)
    (denseValueGroupOfPositiveCorank_realHahnSeriesField hHahnFieldIsLargeAndComplete hDv kk gr κ p hinf hH) K hV hExistsLocalUniformization hF hPC a ha FF hG ℓA hℓA Θ Θi hTH
    (fun {e'} Θ' Θi' => ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P (s : Fin e' → AbsorbingWords.RealHahnSeriesField κ),
      PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → Θ'.act P s f = P f ∧ Θi'.act P s f = P f) hfix A hA S₁ hS₁ ρ₀ hρ₀ D hD

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
