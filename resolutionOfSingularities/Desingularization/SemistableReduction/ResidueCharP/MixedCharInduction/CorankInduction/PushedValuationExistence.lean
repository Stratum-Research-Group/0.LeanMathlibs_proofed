import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamilyMapExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleTorusExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FamilyGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianDerivationsExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallPropertyOfJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPushPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfThetaAdditivity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationImmediate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionsOfBounded
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointTransitionAtBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedSolutionExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericInverseSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaNearPushedPointOfUniformCloseness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawOfCompatibleFamilyMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingOfTori
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BallLemma
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBoundOfDivisorChart
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedValuationData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FullnessOfMonomialUniformization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CompatibleFamilyMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GroupLawOfCompatibleFamilyMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.NearPointUniformlyClose
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaNearOfNearPoints
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.SolutionsGeneric
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.InverseSolutionsGeneric
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GaussNormPreservation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TorusOfParameter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaPlusExistence
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TorusAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesHahn
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericPreEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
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
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem isGaussTuple_append_shiftVar (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) :
    IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := by
  have : CompleteSpace (OfResidueField κ) := (hLargeAndComplete kk gr κ p H.inf H.hahn).2
  exact isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga

theorem exists_pushedValuationData_of_isThetaPlus_of_isFull (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (hLH : ChartPointsExtendToHenselization gr.Eb (OfResidueField κ)) (hP1 : ExistsProductChart gr.Eb (OfResidueField κ)) (Y : PushedEmbedding X)
    (H : PushHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw)
    (hTh : ∃ Θp, IsThetaPlus Y Θp) (hτ : ∃ τ, IsTorusOfParameter Y τ) (hfull : IsFull (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c :=
  exists_pushedValuationData_of_isPushedFamily Y H.preserves_center_lowers_corank (isGaussTuple_append_shiftVar hLargeAndComplete Y H)
    (fun t => (exists_isCompatibleFamilyMap hLargeAndComplete hLH hP1 Y H hIso t).elim fun Φ₁ h => ⟨Φ₁, isPushedFamily_of_isCompatibleFamilyMap h (hGrp t Φ₁ h)⟩) hTh hτ hfull

theorem exists_isTorusOfParameter_of_isLargeAndComplete (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) : ∃ τ, IsTorusOfParameter Y τ := by
  have : CompleteSpace (OfResidueField κ) := (hLargeAndComplete kk gr κ p H.inf H.hahn).2
  have : IsAlgClosed (OfResidueField κ) := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  exact exists_isTorusOfParameter_of_familiesExtend hLargeAndComplete (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions gr.Eb (OfResidueField κ)) Y H

theorem hasMonomialLocalUniformization_embedding_fieldRange (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hLH : ChartPointsExtendToHenselization gr.Eb (OfResidueField κ)) (hP1 : ExistsProductChart gr.Eb (OfResidueField κ)) (Y : PushedEmbedding X)
    (H : PushHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y) : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange := by
  refine GaussVariableAdjoin.hasMonomialLocalUniformization_of_isTorusAction hLargeAndComplete hDv Y H (fun i => ?_) (exists_isTorusOfParameter_of_isLargeAndComplete hLargeAndComplete Y H)
  obtain ⟨t, ht⟩ := H.tor i
  obtain ⟨Φ₁, hC⟩ := exists_isCompatibleFamilyMap hLargeAndComplete hLH hP1 Y H hIso t
  exact ⟨Φ₁, isTorusAction_of_isCompatibleFamilyMap hLargeAndComplete Y H t i ht Φ₁ hC⟩

theorem full_embeddingRange (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hLH : ChartPointsExtendToHenselization gr.Eb (OfResidueField κ)) (hP1 : ExistsProductChart gr.Eb (OfResidueField κ)) (Y : PushedEmbedding X)
    (H : PushHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y) : IsFull (normValuation _) Y.Q.fieldRange :=
  GaussVariableAdjoin.isFull_of_hasMonomialLocalUniformization hLargeAndComplete hDv (PushedFamilyExistence.jacobianBound_of_divisorChart hDv) Y H (hasMonomialLocalUniformization_embedding_fieldRange hLargeAndComplete hDv hLH hP1 Y H hIso)

theorem exists_pushedValuationData_of_hasGroupLaw (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hN1 : ThetaNearOfHypotheses.{u}) (hN2 : ThetaAddOfHypotheses.{u}) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw) :
    ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  obtain ⟨hBig, hC⟩ := hLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (OfResidueField κ) := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  have hLH : ChartPointsExtendToHenselization gr.Eb (OfResidueField κ) := chartPointsExtendToHenselization_of_isGround hw
  have hP1 : ExistsProductChart gr.Eb (OfResidueField κ) := existsProductChart hw
  exact exists_pushedValuationData_of_isThetaPlus_of_isFull hLargeAndComplete hLH hP1 Y H hIso hGrp (exists_isThetaPlus hLargeAndComplete hN1 hN2 Y H) (exists_isTorusOfParameter_of_isLargeAndComplete hLargeAndComplete Y H)
    (full_embeddingRange hLargeAndComplete hDv hLH hP1 Y H hIso)

end

theorem hasMonomialLocalUniformization_firstField_of_isLargeAndComplete (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) : UniformCloseness.EluPlusOfHypotheses.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hC⟩ := hLargeAndComplete kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (OfResidueField κ) := Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  exact hasMonomialLocalUniformization_embedding_fieldRange hLargeAndComplete hDv (chartPointsExtendToHenselization_of_isGround hw) (existsProductChart hw) Y H (familyPreservesGaussNorm_of_pushHypotheses hLargeAndComplete hDv Y H)

theorem pushFull_of_additiveHypothesis (hLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _))
    (hNearPointUniformlyClose : UniformCloseness.NearPointUniformlyCloseOfJacobianBound.{u}) (hN2 : ThetaAddOfHypotheses.{u}) : ExistsPushedFamilies.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ _ p _ _ hinf hH K₀ j T hess hai hUnitMonomialForm hvff hfull N a ha n FF htor nA ℓA X he hcap Y hYF hYM
  have H : PushHypotheses K₀ T a FF ℓA X Y := ⟨hinf, hH, hess, hai, hUnitMonomialForm, hvff, hfull, ha, htor, he, hcap, hYF, hYM⟩
  exact exists_pushedValuationData_of_hasGroupLaw hLargeAndComplete hDv (UniformCloseness.thetaNearOfHypotheses_of_nearPointUniformlyClose hLargeAndComplete hDv hNearPointUniformlyClose (hasMonomialLocalUniformization_firstField_of_isLargeAndComplete hLargeAndComplete hDv)) hN2 Y H (familyPreservesGaussNorm_of_pushHypotheses hLargeAndComplete hDv Y H)
    (hasGroupLaw_of_isCompatibleFamilyMap hLargeAndComplete hDv Y H (hasMonomialLocalUniformization_firstField_of_isLargeAndComplete hLargeAndComplete hDv kk gr κ p hinf hH K₀ j T N n nA a FF ℓA X Y H))

end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
