import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallLemmaAcrossValuations
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
noncomputable section

open scoped NNReal
open MvPolynomial
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.BallAcrossValuations
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations

theorem ballAcrossValuations : BallAcrossValuations.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ _ _ K hK _ N a _ n FF nA ℓA
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := hK.2.1
  haveI : IsAlgClosed gr.Eb := hw.1
  exact ballLemmaAcrossValuationsFor_of_isGround (k := gr.Eb) (Ω := AbsorbingWords.RealHahnSeriesField κ) hw p K a FF ℓA

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.BallAcrossValuations
