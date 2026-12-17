import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianDerivations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def JacobianDerivatives : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ p => ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)),
  IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily K a) (nA : ℕ) (ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) K) (AbsorbingWords.RealHahnSeriesField κ) 1),
  ExistsJacobianDerivationsOver p K a FF ℓA

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
