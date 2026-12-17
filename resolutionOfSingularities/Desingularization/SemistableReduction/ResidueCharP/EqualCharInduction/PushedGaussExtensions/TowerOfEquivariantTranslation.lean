import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FirstChartOfTower
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GradedTrivialExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventualLocalHenselizationMembership
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerOverChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HahnGroundTowers
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnSeriesFieldTowerProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushTowerOverChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.EntireLetterThetaPush
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation

theorem existsTowerWithBound_of_equivariantTranslationAction (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hT : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.ExistsEquivariantTranslationAction.{u})
    (hK : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => ExistsPushTowerOverChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.ExistsTowerWithBound.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH K hV hMonomialLocalUniformization hF hPC N a ha n FF hG t₀ j₀ sd nA ℓA hℓA A hA
    S₁ hS₁ ρ₀ hρ₀ D hD
  obtain ⟨hB, hcomp⟩ := hLargeCompleteAmbientField kk gr κ p hinf hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  have : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  obtain ⟨e, Θ, Θi, ⟨hTH⟩, hfix⟩ :=
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.EntireLetterTheta.exists_entireLetter_thetaPushProperties hT p hinf hH K hV a ha FF hG t₀ j₀ sd
  exact ChartTower.exists_firstChart_chartTower p hB (hK kk gr κ p hinf hH)
    (Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.existsGradedTrivialExtension_hahnSeriesField hLargeCompleteAmbientField kk gr κ p hinf hH) (Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.memLocalHenselizationEventually_hahnSeriesField hLargeCompleteAmbientField kk gr κ p hinf hH)
    (Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.denseValueGroupOfPositiveCorank_hahnSeriesField hLargeCompleteAmbientField hDv kk gr κ p hinf hH) K hV hMonomialLocalUniformization hF hPC a ha FF hG ℓA hℓA Θ Θi hTH
    (fun {e'} Θ' Θi' => ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P (s : Fin e' → AbsorbingWords.RealHahnSeriesField κ),
      PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → Θ'.act P s f = P f ∧ Θi'.act P s f = P f)
    hfix A hA S₁ hS₁ ρ₀ hρ₀ D hD

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
