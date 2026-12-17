import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartCast
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]

theorem exists_finset_containing_radius_witnesses [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (A : FormalFlow L)
    (hth : 0 < A.radius) {γ : ℝ≥0} (hγ : 1 < γ) :
    ∃ W : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ x ∈ W, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ∧
        (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ W ∧ A.coeff e f ∈ W) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ W ∧ A.coeff e f ∈ W) := by
  classical
  have hpair : ∀ (f : L) (e : ℕ), ∀ x ∈ ({(f : Desingularization.AbsorbingWords.RealHahnSeries κ), A.coeff e f} : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)), x ∈ L := by
    intro f e x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact f.2
    · exact StabilizingChartTheoremCorankZero.coeff_mem A e f
  obtain ⟨W₁, hW₁, hT₁⟩ : ∃ W₁ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ x ∈ W₁, x ∈ L) ∧
      (A.IsTightAt A.radius → ∃ (f : L) (e : ℕ), 0 < e ∧ (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ∧
        (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ W₁ ∧ A.coeff e f ∈ W₁) := by
    by_cases ht : A.IsTightAt A.radius
    · obtain ⟨f, e, he, hf0, heq⟩ := ht
      exact ⟨{(f : Desingularization.AbsorbingWords.RealHahnSeries κ), A.coeff e f}, hpair f e,
        fun _ => ⟨f, e, he, hf0, heq, by simp, by simp⟩⟩
    · exact ⟨∅, by simp, fun h => absurd h ht⟩
  obtain ⟨W₂, hW₂, hT₂⟩ : ∃ W₂ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ x ∈ W₂, x ∈ L) ∧
      (A.radius < A.cap → ∃ (f : L) (e : ℕ) (t : ℝ≥0), t < A.radius * γ ∧ ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ < ‖A.coeff e f‖₊ * t ^ e ∧
        (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ W₂ ∧ A.coeff e f ∈ W₂) := by
    by_cases hc : A.radius < A.cap
    · obtain ⟨f, e, t, ht, hft⟩ := exists_norm_lt_coeff_mul_pow_of_radius_lt_radiusCap A hth hc hγ
      exact ⟨{(f : Desingularization.AbsorbingWords.RealHahnSeries κ), A.coeff e f}, hpair f e,
        fun _ => ⟨f, e, t, ht, hft, by simp, by simp⟩⟩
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
end PushedRefinement
end Desingularization.LogResolution.PushedBall
