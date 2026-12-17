import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TightRadiusWitness
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionUnfold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.EntireAdditiveLetterData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaLettersFixingSemiinvariants
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace TowerPushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction hiding exists_finset_tight_and_radius_witnesses
section
variable {k κ : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [IsAlgClosed κ]

theorem exists_finset_witnesses_tight_and_radius [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] {L : IntermediateField k (OfResidueField κ)} (A : FormalFlow L)
    (hth : 0 < A.radius) {γ : ℝ≥0} (hγ : 1 < γ) :
    ∃ W : Finset (OfResidueField κ), (∀ x ∈ W, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : OfResidueField κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : OfResidueField κ)‖₊ ∧
        (f : OfResidueField κ) ∈ W ∧ A.coeff e f ∈ W) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : OfResidueField κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : OfResidueField κ) ∈ W ∧ A.coeff e f ∈ W) := by
  classical
  obtain ⟨W₁, hW₁, hT₁⟩ : ∃ W₁ : Finset (OfResidueField κ), (∀ x ∈ W₁, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : OfResidueField κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : OfResidueField κ)‖₊ ∧
        (f : OfResidueField κ) ∈ W₁ ∧ A.coeff e f ∈ W₁) := by
    by_cases ht : A.IsTightAt A.radius
    · obtain ⟨f, e, he, hf0, heq⟩ := ht
      refine ⟨{(f : OfResidueField κ), A.coeff e f}, fun x hx => ?_, fun _ => ⟨f, e, he, hf0, heq, by simp, by simp⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f.2
      · exact StabilizingGaussExtensionCorankZero.coeff_mem A e f
    · exact ⟨∅, by simp, fun h => absurd h ht⟩
  obtain ⟨W₂, hW₂, hT₂⟩ : ∃ W₂ : Finset (OfResidueField κ), (∀ x ∈ W₂, x ∈ L) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : OfResidueField κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : OfResidueField κ) ∈ W₂ ∧ A.coeff e f ∈ W₂) := by
    by_cases hc : A.radius < A.cap
    · obtain ⟨f, e, t, ht, hft⟩ := exists_lt_coeff_mul_pow_of_radius_lt_radiusBound A hth hc hγ
      refine ⟨{(f : OfResidueField κ), A.coeff e f}, fun x hx => ?_, fun _ => ⟨f, e, t, ht, hft, by simp, by simp⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f.2
      · exact StabilizingGaussExtensionCorankZero.coeff_mem A e f
    · exact ⟨∅, by simp, fun h => absurd h hc⟩
  refine ⟨W₁ ∪ W₂, fun x hx => ?_, fun h => ?_, fun h => ?_⟩
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact hW₁ x hx
    · exact hW₂ x hx
  · obtain ⟨f, e, he, hf0, heq, h1, h2⟩ := hT₁ h
    exact ⟨f, e, he, hf0, heq, Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
  · obtain ⟨f, e, t, ht, hft, h1, h2⟩ := hT₂ h
    exact ⟨f, e, t, ht, hft, Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩

end
end TowerPushedValuation
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
