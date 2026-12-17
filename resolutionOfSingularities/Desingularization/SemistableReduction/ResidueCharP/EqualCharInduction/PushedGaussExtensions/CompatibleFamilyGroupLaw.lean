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
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedGaussOfEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BallAcrossValuations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBoundOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldParameters
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldIsFull
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivatives
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivativesOfMonomialDivisor
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbedding
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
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

theorem hasGroupLaw_of_isCompatibleFamilyMap (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hE₁ : HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange) :
    ∀ t Φ₁, IsCompatibleFamilyMap Y t Φ₁ → Φ₁.HasGroupLaw := by
  intro t Φ₁ hC
  obtain ⟨hBig, hCS⟩ := hLargeCompleteAmbientField kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have := hCS
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hBig.ground
  have hDiv := hDv kk gr κ p H.inf H.hahn
  have hLF : ChartHenselizationIsLocalIdempotent gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (ValuationCharts.GroundFields.chartRingsNormal hw)
  have hK₀ : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  have hEK : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    ((torusInvariantValuationIsGauss_of_isGround hw hDiv) K₀ j T N a H.ess H.ai H.ga (fun i => by
      obtain ⟨t, ht⟩ := H.tor i; exact ⟨FF t, ht⟩)).2 hK₀
  have hJ := PushedFamilyExistence.jacobianBound_of_divisorOfMonomialIsMonomial hDv kk gr κ p H.inf H.hahn (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hBQ := BallAcrossValuations.ballAcrossValuations kk gr κ p H.inf H.hahn (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hg1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have hF₁ := GaussVariableAdjoin.isFull_pushedField_of_hasMonomialLocalUniformization hLargeCompleteAmbientField hDv (PushedFamilyExistence.jacobianBound_of_divisorOfMonomialIsMonomial hDv) Y H hE₁
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.hasGroupLaw_of_isCompatibleFamilyMap hw (existsProductChart hw) (chartPointsExtendToHenselization_of_isGround hw) hLF (ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv)
    (ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv) hJ hBQ Y H.preserves_center_lowers_corank H.ga hg1 hE₁ hF₁ H.cap t Φ₁ hC

end
end PushedFamily
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
