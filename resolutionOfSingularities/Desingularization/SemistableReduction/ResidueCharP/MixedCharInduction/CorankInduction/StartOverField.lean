import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def ExistsStartOverField : Prop := Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ =>
  ∀ (K₀ : IntermediateField gr.Eb (OfResidueField κ)) (jT : ℕ) (T : Fin jT → OfResidueField κ), Algebra.EssFiniteType gr.Eb K₀ →
  IsGaussTuple (normValuation _) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) → HasMonomialLocalUniformizationEverywhere (normValuation _) K₀ →
  ∀ (K : IntermediateField gr.Eb (OfResidueField κ)), K = adjoinParams K₀ T → IsRankOneValuedFunctionField gr.Eb (restrictValuation (normValuation _) K) → HasMonomialLocalUniformization (normValuation _) K → IsFull (normValuation _) K →
  HasPositiveCorank (normValuation _) K → ∀ (N : ℕ) (a : Fin N → OfResidueField κ) (j₀ : Fin N), IsGaussTuple (normValuation _) K.val a 1 →
  ∀ M : IntermediateField gr.Eb (OfResidueField κ), adjoinParams K a ≤ M → Algebra.trdeg gr.Eb M < Cardinal.aleph0 →
  ∃ (u : OfResidueField κ) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ IsGaussTuple (normValuation _) M.val ![u] ![r] ∧ ∃ Φ : ParameterFamily (adjoinParams K ![u]) a,
    Nonempty (Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.EntireAdditiveLetterData Φ j₀) ∧ Φ.HasGroupLaw ∧ Φ.ActsTriviallyOnGraded ∧ Φ.g u = u ∧ ∀ i, Φ.g (T i) = T i

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
