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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnFieldHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ChartTowerHahnField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaLettersFixingSemiinvariants
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ValuationChartTower
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOfThetaAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerDataDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsCondition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord

theorem existsTowerWithBound_of_existsTowerOverField (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (hT : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ExistsEquivariantMultiLetter.{u})
    (hK : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => ExistsTowerOverField gr.Eb (OfResidueField κ)) : ExistsTowerWithBound.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hinf hH K hV hMonomialLocalUniformization hF hPC N a ha n FF hG t₀ j₀ sd nA ℓA hℓA A hA S₁ hS₁ ρ₀ hρ₀ D hD
  obtain ⟨hB, hcomp⟩ := hLargeAndComplete kk gr κ p hinf hH
  have : IsAlgClosed (OfResidueField κ) := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  have := hcomp
  have : IsAlgClosed gr.Eb := gr.ground.1
  obtain ⟨e, Θ, Θi, ⟨hTH⟩, hfix⟩ := ThetaLetters.exists_theta_letters_fixing_semiinvariants hT p hinf hH K hV a ha FF hG t₀ j₀ sd
  exact ValuationChartTower.exists_valuationChart_forall_exists_chartTower p (Desingularization.SemistableReduction.MixedCharHahnFields.normValuation_natCast_p_lt_one kk (κ := κ) p) hB (hK kk gr κ p hinf hH)
    (henselianExtension_hahnField hLargeAndComplete kk gr κ p hinf hH) (henselizationBound_hahnField hLargeAndComplete kk gr κ p hinf hH)
    (denseValueGroup_hahnField hLargeAndComplete hDv kk gr κ p hinf hH) K hV hMonomialLocalUniformization hF hPC a ha FF hG ℓA hℓA Θ Θi hTH
    (fun {e'} Θ' Θi' => ∀ f : K, (∀ t, (FF t).IsSemiInvariant f) → (FF t₀).g f = f → ∀ P (s : Fin e' → OfResidueField κ),
      PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → Θ'.act P s f = P f ∧ Θi'.act P s f = P f) hfix A hA S₁ hS₁ ρ₀ hρ₀ D hD

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
