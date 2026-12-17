import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.DominantTerm
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingTermCount
open Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem leadingTerm_C (r : ℝ≥0) {c : Ω} (hc : c ≠ 0) : HighestTerm w r (PowerSeries.C c) 0 (w c) := by
  refine ⟨by simp, fun i => ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [PowerSeries.coeff_C, hi.ne']
  · simp [PowerSeries.coeff_C, (Nat.pos_of_ne_zero (by omega : i ≠ 0)).ne', valuation_pos hc]

theorem leadingTerm_X_pow (r : ℝ≥0) (hr : 0 < r) (q : ℕ) :
    HighestTerm w r ((PowerSeries.X : PowerSeries Ω) ^ q) q (r ^ q) := by
  refine ⟨by simp [PowerSeries.coeff_X_pow], fun i => ?_, fun i hi => ?_⟩
  · by_cases h : i = q
    · subst h
      simp [PowerSeries.coeff_X_pow]
    · simp [PowerSeries.coeff_X_pow, h]
  · have h : i ≠ q := by omega
    simp [PowerSeries.coeff_X_pow, h, pow_pos hr q]

theorem count_taylor_le (ψ : Polynomial Ω) {T b : Ω} {s σ : ℝ≥0} {q : ℕ} (hs : w (T - b) = s)
    (hsq : s ^ q = σ) :
    count (taylor b ψ) (fun τ => w τ ≤ s) ≤ count ψ (fun τ => w (T - τ) ^ q ≤ σ) := by
  classical
  have hr : (taylor b ψ).roots.map (fun x => 1 * x + b) = ψ.roots := by
    have := map_roots_comp_C_mul_X_add_C ψ 1 b isUnit_one
    rwa [map_one, one_mul, ← taylor_apply] at this
  unfold count
  rw [← hr, Multiset.filter_map, Multiset.card_map]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ ?_)
  intro Y hY
  simp only [Function.comp, one_mul]
  rw [← hsq]
  have h1 : T - (Y + b) = (T - b) - Y := by ring
  rw [h1]
  have h2 : w ((T - b) - Y) ≤ s := le_trans (w.map_sub _ _) (max_le hs.le hY)
  exact pow_le_pow_left₀ zero_le h2 q

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingTermCount
