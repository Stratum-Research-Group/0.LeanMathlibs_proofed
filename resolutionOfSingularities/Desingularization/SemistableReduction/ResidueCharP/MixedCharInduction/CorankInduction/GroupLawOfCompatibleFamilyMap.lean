import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfCompatibleFamilyMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianDerivationsExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPropertyOfJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPushPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingOfTori
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BallLemma
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBoundOfDivisorChart
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FullnessOfMonomialUniformization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesHahn
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericPreEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValueAlgebra
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SeriesOverPerfectSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LocalizationEvaluation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EvalOnClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.TransportedPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.RangeClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantParameters
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LetterStep
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordSetup
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianValue
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussPointIndependence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ResidueFieldOfPoint
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem hasGroupLaw_of_isCompatibleFamilyMap (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) (hE₁ : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange) :
    ∀ t Φ₁, IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw := by
  intro t Φ₁ hC
  obtain ⟨hBig, hCS⟩ := hLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hCS
  have : IsAlgClosed (OfResidueField κ) := LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  have hDiv := hDv kk gr κ p H.inf H.hahn
  have hLF : ChartHenselizationIsLocalIdempotent gr.Eb (OfResidueField κ) (normValuation _) := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw)
  have hK₀ : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  have hEK : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    ((torusInvariantValuationIsGauss_of_isGround hw hDiv) K₀ j T N a H.ess H.ai H.ga (fun i => by
      obtain ⟨t, ht⟩ := H.tor i; exact ⟨FF t, ht⟩)).2 hK₀
  have hJ := PushedFamilyExistence.jacobianBound_of_divisorChart hDv kk gr κ p H.inf H.hahn (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hBQ := BallLemma.ballLemma kk gr κ p H.inf H.hahn (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hg1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have hF₁ := GaussVariableAdjoin.isFull_of_hasMonomialLocalUniformization hLargeAndComplete hDv (PushedFamilyExistence.jacobianBound_of_divisorChart hDv) Y H hE₁
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.hasGroupLaw_of_isCompatibleFamilyMap hw (existsProductChart hw) (chartPointsExtendToHenselization_of_isGround hw) hLF (ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv)
    (ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv) hJ hBQ Y H.preserves_center_lowers_corank H.ga hg1 hE₁ hF₁ H.cap t Φ₁ hC

end
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
