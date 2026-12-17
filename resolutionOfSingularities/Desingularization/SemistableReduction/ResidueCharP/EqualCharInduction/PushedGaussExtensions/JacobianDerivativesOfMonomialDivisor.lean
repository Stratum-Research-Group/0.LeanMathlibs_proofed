import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianDerivationsExistence
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.JacobianDerivatives
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
open IntermediateField
open Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
theorem jacobianDerivatives_of_divisorOfMonomialIsMonomial (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) :
    JacobianDerivatives.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K hvff hE N a _ha n FF nA ℓA
  have hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hvff.2.1
  haveI : IsAlgClosed gr.Eb := hg.1
  haveI : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := inferInstance
  haveI : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  exact ContinuousDerivations.existsJacobianDerivationsOver_of_divisorOfMonomialIsMonomial hg (hDv kk gr κ p hrk hH) hE

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
