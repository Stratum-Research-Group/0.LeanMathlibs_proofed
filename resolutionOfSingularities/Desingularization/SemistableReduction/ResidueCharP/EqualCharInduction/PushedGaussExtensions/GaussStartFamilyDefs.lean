import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def ExistsGaussStartFamily : Prop := Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ =>
  ∀ (K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (jT : ℕ) (T : Fin jT → AbsorbingWords.RealHahnSeriesField κ), Algebra.EssFiniteType gr.Eb K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  ∀ (K : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)), K = adjoinParams K₀ T → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K →
  HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → AbsorbingWords.RealHahnSeriesField κ) (j₀ : Fin N), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ), adjoinParams K a ≤ M → Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ (u : AbsorbingWords.RealHahnSeriesField κ) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ IsGaussTuple (normValuation _) M.val ![u] ![r] ∧ ∃ Φ : ParameterFamily (adjoinParams K ![u]) a,
    Nonempty (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingFamilyData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧ ∀ i, Φ.g (T i) = T i

end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
