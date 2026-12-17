import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DivisibilityBlocks
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.LucasDivisibility

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma round_decreasing {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : IsAlmostIterativeSubalgebra v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, T v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (hδB : δ ≤ B) {g : K} :
    ∀ M, ∀ h ∈ A, (∃ x ∈ A, g - h = W * x) → (∀ n, t v θ ρ h n ≤ B) →
      (∀ n, q * (M + 1) ≤ n → t v θ ρ h n ≤ δ) → (∀ n, n < q → t v θ ρ (g - h) n ≤ ϑ * B) →
      ∃ h ∈ A, (∃ x ∈ A, g - h = W * x) ∧ (∀ n, t v θ ρ h n ≤ B) ∧
        (∀ n, q ≤ n → t v θ ρ h n ≤ δ) ∧ (∀ n, n < q → t v θ ρ (g - h) n ≤ ϑ * B) := by
  intro M
  induction M with
  | zero =>
    intro h hh hx hB htop hlow
    exact ⟨h, hh, hx, hB, fun n hn => htop n (by simpa using hn), hlow⟩
  | succ M ih =>
    intro h hh hx hB htop hlow
    obtain ⟨h1, h2⟩ := block_succ hS hqa hϑ hE hcδ hϑδ hh hB (M + 1) htop
    have hDA : coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1) ∈ A :=
      A.mul_mem (hS.stab h hh _) (A.pow_mem (A.mul_mem hW hα) _)
    refine ih (h - coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1)) (A.sub_mem hh hDA) ?_ ?_ h1 ?_
    · obtain ⟨x, hxA, hxe⟩ := hx
      refine ⟨x + coeffMap θ (q * (M + 1)) h * α * (W * α) ^ M, A.add_mem hxA
        (A.mul_mem (A.mul_mem (hS.stab h hh _) hα) (A.pow_mem (A.mul_mem hW hα) _)), ?_⟩
      linear_combination hxe
    · intro n
      by_cases hn : q * (M + 1) ≤ n
      · exact (h1 n hn).trans hδB
      · show T v ρ (θ (h - coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1))) n ≤ B
        rw [map_sub]
        exact (gaussNorm_sub_le _ _ _).trans (max_le (hB n) ((h2 n (by omega)).trans (hϑδ.trans hδB)))
    · intro n hn
      have hq1 : q * 1 ≤ q * (M + 1) := Nat.mul_le_mul_left q (by omega)
      rw [mul_one] at hq1
      have hqn : n < q * (M + 1) := by omega
      show T v ρ (θ (g - (h - coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1)))) n ≤ ϑ * B
      have e : g - (h - coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1)) =
          (g - h) + coeffMap θ (q * (M + 1)) h * (W * α) ^ (M + 1) := by ring
      rw [e, map_add]
      exact (gaussNorm_add_le _ _ _).trans (max_le (hlow n hn) (h2 n hqn))

lemma round {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : IsAlmostIterativeSubalgebra v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, T v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    {B δ : ℝ≥0} (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (hδB : δ ≤ B) (hδ : 0 < δ) {g : K}
    (hg : g ∈ A) (hB : ∀ n, t v θ ρ g n ≤ B) :
    ∃ h ∈ A, (∃ x ∈ A, g - h = W * x) ∧ (∀ n, t v θ ρ h n ≤ B) ∧
      (∀ n, q ≤ n → t v θ ρ h n ≤ δ) ∧ (∀ n, n < q → t v θ ρ (g - h) n ≤ ϑ * B) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((hS.conv g hg).eventually_lt_const hδ)
  refine round_decreasing hS hqa hW hα hϑ hE hcδ hϑδ hδB N0 g hg ⟨0, A.zero_mem, by ring⟩ hB
    (fun n hn => (hN0 n ?_).le) (fun n _ => ?_)
  · have : 1 * (N0 + 1) ≤ q * (N0 + 1) := Nat.mul_le_mul_right (N0 + 1) hq
    rw [one_mul] at this
    omega
  · show T v ρ (θ (g - g)) n ≤ ϑ * B
    rw [sub_self, map_zero, gaussNorm_zero]
    positivity

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.LucasDivisibility
