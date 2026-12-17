import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
universe u

def ExistsChartShiftFixingAdjoined : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (jT : ℕ) (T : Fin jT → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), K = adjoinParams K₀ T → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K →
  IsFull (normValuation _) K → HasPositiveCorank (normValuation _) K →
  ∃ (C : ValuationChart (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K) (j : Fin C.c), ∀ (P Q : K →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ) (b : AbsorbingWords.RealHahnSeriesField κ),
    PreservesValuation (normValuation _) P → ‖b‖ < 1 → IsCoordShift C j P b Q → HasSameLeadingTerms P Q → ∀ i (f : K), (f : AbsorbingWords.RealHahnSeriesField κ) = T i →
      Q f = P f

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
