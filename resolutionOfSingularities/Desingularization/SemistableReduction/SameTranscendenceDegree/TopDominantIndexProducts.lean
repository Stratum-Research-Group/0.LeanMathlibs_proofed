import Desingularization.SemistableReduction.SameTranscendenceDegree.TaylorMapTruncation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isTopDominantIndex_zero_radius {F : PowerSeries Ω} {γ : ℝ≥0} (hγ : 0 < γ) (h0 : w (PowerSeries.coeff 0 F) = γ) :
    IsTopDominantIndex w 0 F 0 γ := by
  refine ⟨by simpa using h0, fun m => ?_, fun m hm => ?_⟩
  · rcases m with _ | m
    · rw [pow_zero, mul_one, h0]
    · simp
  · rcases m with _ | m
    · exact absurd hm (lt_irrefl 0)
    · simpa using hγ

theorem isTopDominantIndex_of_linear {r : ℝ≥0} (hr : r < 1) {c0 c1 : Ω} (hc : c0 ≠ 0) (hc1 : w c1 ≤ w c0) {F : PowerSeries Ω}
    (hF : ∀ m, PowerSeries.coeff m F = if m = 0 then c0 else if m = 1 then c1 else 0) :
    IsTopDominantIndex w r F 0 (w c0) := by
  have hpos : 0 < w c0 := by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact hc
  refine ⟨by simp [hF], fun m => ?_, fun m hm => ?_⟩
  · rcases m with _ | _ | m
    · simp [hF]
    · simp only [hF, zero_add, one_ne_zero, pow_one, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans
        (mul_le_of_le_one_right (by positivity) hr.le)
    · simp [hF]
  · rcases m with _ | _ | m
    · exact absurd hm (lt_irrefl 0)
    · simp only [hF, zero_add, one_ne_zero, pow_one, ↓reduceIte]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc1 (by positivity))
        (mul_lt_of_lt_one_right hpos hr)
    · simpa [hF] using hpos

theorem isTopDominantIndex_one {r : ℝ≥0} (hr : r < 1) : IsTopDominantIndex w r (1 : PowerSeries Ω) 0 1 := by
  have := isTopDominantIndex_of_linear (w := w) hr (c0 := (1 : Ω)) (c1 := 0) one_ne_zero (by simp) (F := 1)
    (fun m => by rw [PowerSeries.coeff_one]; split_ifs <;> simp_all)
  simpa using this

theorem isTopDominantIndex_prod_pow (hT : TopDominantIndexCalculus Ω w) {r : ℝ≥0} (hr0 : 0 < r) (hr : r < 1) {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries Ω) (γ : ι → ℝ≥0) (n : ι → ℕ) (hF : ∀ j ∈ s, IsTopDominantIndex w r (F j) 0 (γ j))
    (hγ : ∀ j ∈ s, 0 < γ j) : IsTopDominantIndex w r (∏ j ∈ s, F j ^ n j) 0 (∏ j ∈ s, γ j ^ n j) := by
  classical
  have hpow : ∀ j ∈ s, ∀ m : ℕ, IsTopDominantIndex w r (F j ^ m) 0 (γ j ^ m) := by
    intro j hj m
    induction m with
    | zero => simpa using isTopDominantIndex_one (w := w) hr
    | succ m ih =>
      have := (hT r hr0).1 _ _ 0 0 _ _ (pow_pos (hγ j hj) m) (hγ j hj) ih (hF j hj)
      simpa [pow_succ] using this
  induction s using Finset.induction_on with
  | empty => simpa using isTopDominantIndex_one (w := w) hr
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := hpow a (Finset.mem_insert_self a s) (n a)
    have h2 := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hγ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hpow j (Finset.mem_insert_of_mem hj))
    have := (hT r hr0).1 _ _ 0 0 _ _ (pow_pos (hγ a (Finset.mem_insert_self a s)) _)
      (Finset.prod_pos fun j hj => pow_pos (hγ j (Finset.mem_insert_of_mem hj)) _) h1 h2
    simpa using this

end

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
