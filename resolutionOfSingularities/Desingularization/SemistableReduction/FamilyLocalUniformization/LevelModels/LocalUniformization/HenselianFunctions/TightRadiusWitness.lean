import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartCastLemmas
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction

section
variable {k κ : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Field κ] [Algebra k (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed κ]

theorem exists_finset_tight_and_radius_witnesses [CompleteSpace (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] {L : IntermediateField k (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L)
    (hth : 0 < A.radius) {γ : ℝ≥0} (hγ : 1 < γ) :
    ∃ W : Finset (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), (∀ x ∈ W, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)‖₊ ∧
        (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ∈ W ∧ A.coeff e f ∈ W) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ∈ W ∧ A.coeff e f ∈ W) := by
  classical
  obtain ⟨W₁, hW₁, hT₁⟩ : ∃ W₁ : Finset (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), (∀ x ∈ W₁, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)‖₊ ∧
        (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ∈ W₁ ∧ A.coeff e f ∈ W₁) := by
    by_cases ht : A.IsTightAt A.radius
    · obtain ⟨f, e, he, hf0, heq⟩ := ht
      refine ⟨{(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), A.coeff e f}, fun x hx => ?_, fun _ => ⟨f, e, he, hf0, heq, by simp, by simp⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f.2
      · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankZero.coeff_mem A e f
    · exact ⟨∅, by simp, fun h => absurd h ht⟩
  obtain ⟨W₂, hW₂, hT₂⟩ : ∃ W₂ : Finset (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), (∀ x ∈ W₂, x ∈ L) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) ∈ W₂ ∧ A.coeff e f ∈ W₂) := by
    by_cases hc : A.radius < A.cap
    · obtain ⟨f, e, t, ht, hft⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.exists_lt_coeff_mul_pow_of_radius_lt_radiusBound A hth hc hγ
      refine ⟨{(f : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ), A.coeff e f}, fun x hx => ?_, fun _ => ⟨f, e, t, ht, hft, by simp, by simp⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f.2
      · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankZero.coeff_mem A e f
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
end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
