import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UniformClosenessNearPoint
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.ThetaHypotheses
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.UniformContraction
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def UniformContractionOfJacobianBound : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (j : ℕ)
  (T : Fin j → AbsorbingWords.RealHahnSeriesField κ) (N n nA : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a)
  (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1) (X : ChartTower p (adjoinParams K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  PushedFamilyHypotheses K₀ T a FF ℓA X Y → JacobianBound.{u} → HasMonomialLocalUniformization (normValuation _) Y.Q.fieldRange → IsFull (normValuation _) Y.Q.fieldRange → NearPointUniformlyClose Y

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.UniformContraction
