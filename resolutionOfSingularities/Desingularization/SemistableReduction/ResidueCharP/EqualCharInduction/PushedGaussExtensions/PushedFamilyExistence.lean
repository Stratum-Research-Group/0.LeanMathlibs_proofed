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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedGaussOfEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BallAcrossValuations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBoundOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedValuationDataOfGaussTuple
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldParameters
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldIsFull
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.CompatibleFamilyMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.CompatibleFamilyGroupLaw
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.UniformContraction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldContraction
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussNormPreservation
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedTorusOfFamilyExtension
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedTheta
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.CompatibleFamilyTorus
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivatives
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.ThetaHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem isGaussTuple_append_shiftVar (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) :
    IsGaussTuple (normValuation _) Y.Q.fieldRange.val (Fin.append a Y.c) 1 := by
  have : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := (hLargeCompleteAmbientField kk gr κ p H.inf H.hahn).2
  exact isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga

theorem exists_pushedValuationData_of_hasGroupLaw (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (hLH : ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hP1 : ExistsProductChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (Y : PushedEmbedding X)
    (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw)
    (hTh : ∃ Θp, IsPushedTheta Y Θp) (hτ : ∃ τ, IsPushedTorus Y τ) (hfull : IsFull (normValuation _) Y.Q.fieldRange) :
    ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c :=
  exists_pushedValuationData_of_gaussTuple Y H.preserves_center_lowers_corank (isGaussTuple_append_shiftVar hLargeCompleteAmbientField Y H)
    (fun t => (exists_isCompatibleFamilyMap hLargeCompleteAmbientField hLH hP1 Y H hIso t).elim fun Φ₁ h => ⟨Φ₁, isPushedFamily_of_isCompatibleFamilyMap h (hGrp t Φ₁ h)⟩) hTh hτ hfull

theorem exists_isPushedTorus (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) : ∃ τ, IsPushedTorus Y τ := by
  have : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := (hLargeCompleteAmbientField kk gr κ p H.inf H.hahn).2
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  exact exists_isPushedTorus_of_familyExtension hLargeCompleteAmbientField (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familiesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) Y H

theorem hasMonomialLocalUniformization_pushedField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hLH : ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hP1 : ExistsProductChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (Y : PushedEmbedding X)
    (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y) : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange := by
  refine GaussVariableAdjoin.hasMonomialLocalUniformization_pushedField_of_tori hLargeCompleteAmbientField hDv Y H (fun i => ?_) (exists_isPushedTorus hLargeCompleteAmbientField Y H)
  obtain ⟨t, ht⟩ := H.tor i
  obtain ⟨Φ₁, hC⟩ := exists_isCompatibleFamilyMap hLargeCompleteAmbientField hLH hP1 Y H hIso t
  exact ⟨Φ₁, isTorus_of_isCompatibleFamilyMap hLargeCompleteAmbientField Y H t i ht Φ₁ hC⟩

theorem isFull_pushedField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hLH : ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hP1 : ExistsProductChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (Y : PushedEmbedding X)
    (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y) : IsFull (normValuation _) Y.Q.fieldRange :=
  GaussVariableAdjoin.isFull_pushedField_of_hasMonomialLocalUniformization hLargeCompleteAmbientField hDv (PushedFamilyExistence.jacobianBound_of_divisorOfMonomialIsMonomial hDv) Y H (hasMonomialLocalUniformization_pushedField hLargeCompleteAmbientField hDv hLH hP1 Y H hIso)

theorem exists_pushedValuationData_of_familyPreservesGaussNorm (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hN1 : ThetaNearOfHypotheses.{u}) (hN2 : ThetaAddOfHypotheses.{u}) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y)
    (hGrp : ∀ t (Φ₁ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c)), IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw) :
    ∃ Z : PushedValuationData X, Z.u = Y.u ∧ Z.ru = Y.ru ∧ Z.s' = Y.s' ∧ Z.c = Y.c := by
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hBig.ground
  have hLH : ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := chartPointsExtendToHenselization_of_isGround hw
  have hP1 : ExistsProductChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ) := existsProductChart hw
  exact exists_pushedValuationData_of_hasGroupLaw hLargeCompleteAmbientField hLH hP1 Y H hIso hGrp (exists_isPushedTheta hLargeCompleteAmbientField hN1 hN2 Y H) (exists_isPushedTorus hLargeCompleteAmbientField Y H)
    (isFull_pushedField hLargeCompleteAmbientField hDv hLH hP1 Y H hIso)

end

theorem hasMonomialLocalUniformization_pushedField_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) : UniformContraction.EluPlusPushedField.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hC
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hBig.ground
  exact hasMonomialLocalUniformization_pushedField hLargeCompleteAmbientField hDv (chartPointsExtendToHenselization_of_isGround hw) (existsProductChart hw) Y H (familyPreservesGaussNorm_of_hypotheses hLargeCompleteAmbientField hDv Y H)

theorem existsPushedFamilies_of_thetaAdd (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _))
    (hUniformContraction : UniformContraction.UniformContractionOfJacobianBound.{u}) (hN2 : ThetaAddOfHypotheses.{u}) : ExistsPushedFamilies.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hinf hH K₀ j T hess hai hUnitMonomialForm hvff hfull N a ha n FF htor nA ℓA X he hcap Y hYF hYM
  have H : PushedFamilyHypotheses K₀ T a FF ℓA X Y := ⟨hinf, hH, hess, hai, hUnitMonomialForm, hvff, hfull, ha, htor, he, hcap, hYF, hYM⟩
  exact exists_pushedValuationData_of_familyPreservesGaussNorm hLargeCompleteAmbientField hDv (UniformContraction.thetaNearOfHypotheses_of_hasMonomialLocalUniformization_pushedField hLargeCompleteAmbientField hDv hUniformContraction (hasMonomialLocalUniformization_pushedField_of_largeCompleteAmbientField hLargeCompleteAmbientField hDv)) hN2 Y H (familyPreservesGaussNorm_of_hypotheses hLargeCompleteAmbientField hDv Y H)
    (hasGroupLaw_of_isCompatibleFamilyMap hLargeCompleteAmbientField hDv Y H (hasMonomialLocalUniformization_pushedField_of_largeCompleteAmbientField hLargeCompleteAmbientField hDv kk gr κ p hinf hH K₀ j T N n nA a FF ℓA X Y H))

end PushedFamily
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
