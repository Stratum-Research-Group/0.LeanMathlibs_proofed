import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.UniformClosenessNearCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BallAcrossValuations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.UniformContraction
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

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily

theorem uniformContractionOfJacobianBound_of_largeCompleteAmbientField (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) :
    Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.UniformContraction.UniformContractionOfJacobianBound.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K₀ j T N n nA a FF ℓA X Y H hJ hE₁ hF₁
  obtain ⟨hB, hC⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have : IsAlgClosed gr.Eb := hB.ground.1
  have : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed gr.Eb
  have : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := hC
  have hw := hB.ground
  have hDiv := hDv kk gr κ p hrk hH
  have hE0 : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have h0 := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hEK : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (torusInvariantValuationIsGauss_of_isGround hw hDiv K₀ j T N a H.ess H.ai H.ga
      (fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩)).2 hE0
  exact TransportedPoint.nearPointUniformlyClose_of_preservesCenter hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.expNegEpsBoundedMonotoneTendsToOne_of_isGround hw hDiv) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.nearPointExtendsToField_of_isGround hw hDiv) hEK
    (hJ kk gr κ p hrk hH (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    (Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.BallAcrossValuations.ballAcrossValuations kk gr κ p hrk hH (adjoinParams K₀ T) H.vff hEK N a H.ga n FF nA ℓA)
    Y H.preserves_center_lowers_corank hE₁ hF₁

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
