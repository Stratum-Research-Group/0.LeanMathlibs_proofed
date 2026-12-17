import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.SphericalCompletenessDefs

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace MatchedPairs

variable {F N : Type*} [Field F] [NormedField N]

def AgreeAtLevel (v : Valuation F ℝ≥0) (M : F → N → Prop) (r : ℝ≥0) (x : F) (y : N) : Prop :=
  (v x < r ∧ ‖y‖₊ < r) ∨ (v x = r ∧ M x y)

structure IsValuationMatching (v : Valuation F ℝ≥0) (M : F → N → Prop) : Prop where
  zero : M 0 0
  one : M 1 1
  negone : M (-1) (-1)
  norm : ∀ x y, M x y → ‖y‖₊ = v x
  mul : ∀ x y x' y', M x y → M x' y' → M (x * x') (y * y')
  add : ∀ r x y x' y', AgreeAtLevel v M r x y → AgreeAtLevel v M r x' y' → AgreeAtLevel v M r (x + x') (y + y')
  ex : ∀ x, ∃ y, M x y

variable {v : Valuation F ℝ≥0} {M : F → N → Prop}

theorem IsValuationMatching.neg (h : IsValuationMatching v M) {x : F} {y : N} (hm : M x y) : M (-x) (-y) := by
  simpa using h.mul _ _ _ _ h.negone hm

theorem IsValuationMatching.agreeAtLevel_of_le (h : IsValuationMatching v M) {x : F} {y : N} {r : ℝ≥0} (hm : M x y) (hr : v x ≤ r) : AgreeAtLevel v M r x y := by
  rcases hr.lt_or_eq with h1 | h1
  · exact Or.inl ⟨h1, by rwa [h.norm _ _ hm]⟩
  · exact Or.inr ⟨h1, hm⟩

theorem AgreeAtLevel.matched_of_valuation_eq {x : F} {y : N} {r : ℝ≥0} (hl : AgreeAtLevel v M r x y) (hr : v x = r) : M x y := by
  rcases hl with h1 | h1
  · exact absurd hr h1.1.ne
  · exact h1.2

theorem AgreeAtLevel.nnnorm_lt_of_fst_eq_zero {y : N} {r : ℝ≥0} (hl : AgreeAtLevel v M r 0 y) (hr : 0 < r) : ‖y‖₊ < r := by
  rcases hl with h1 | h1
  · exact h1.2
  · exact absurd (by simpa using h1.1) hr.ne

theorem IsValuationMatching.snd_eq_zero_of_fst_eq_zero (h : IsValuationMatching v M) {y : N} (hm : M 0 y) : y = 0 := by
  have := h.norm _ _ hm
  simpa using this

theorem IsValuationMatching.fst_eq_zero_of_snd_eq_zero (h : IsValuationMatching v M) {x : F} (hm : M x 0) : x = 0 := by
  have := h.norm _ _ hm
  rw [nnnorm_zero] at this
  exact (Valuation.zero_iff v).1 this.symm

theorem IsValuationMatching.of_nnnorm_sub_lt (h : IsValuationMatching v M) {x : F} {y y' : N} (hm : M x y) (hc : ‖y' - y‖₊ < ‖y‖₊) : M x y' := by
  have h0 : ‖y' - y‖₊ < v x := by rwa [← h.norm _ _ hm]
  have := h.add (v x) x y 0 (y' - y) (Or.inr ⟨rfl, hm⟩)
    (Or.inl ⟨by simpa using lt_of_le_of_lt zero_le h0, h0⟩)
  rw [add_zero, add_sub_cancel] at this
  exact this.matched_of_valuation_eq rfl

theorem IsValuationMatching.nnnorm_sub_lt_of_matched (h : IsValuationMatching v M) {x : F} {y y' : N} (hm : M x y) (hm' : M x y') (hx : x ≠ 0) : ‖y - y'‖₊ < v x := by
  have := h.add (v x) x y (-x) (-y') (Or.inr ⟨rfl, hm⟩) (Or.inr ⟨by simp, h.neg hm'⟩)
  rw [add_neg_cancel, ← sub_eq_add_neg] at this
  exact this.nnnorm_lt_of_fst_eq_zero (by simpa [pos_iff_ne_zero] using hx)

theorem IsValuationMatching.inv (h : IsValuationMatching v M) {x : F} {y : N} (hm : M x y) : M x⁻¹ y⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    rw [h.snd_eq_zero_of_fst_eq_zero hm]; simpa using h.zero
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (h.fst_eq_zero_of_snd_eq_zero hm)
  obtain ⟨y', hy'⟩ := h.ex x⁻¹
  have h1 : M 1 (y * y') := by
    have := h.mul _ _ _ _ hm hy'
    rwa [mul_inv_cancel₀ hx] at this
  have h2 : ‖1 - y * y'‖₊ < 1 := by simpa using h.nnnorm_sub_lt_of_matched h.one h1 one_ne_zero
  refine h.of_nnnorm_sub_lt hy' ?_
  have h3 : y⁻¹ - y' = y⁻¹ * (1 - y * y') := by field_simp
  have h4 : ‖y'‖₊ = ‖y⁻¹‖₊ := by
    rw [h.norm _ _ hy', nnnorm_inv, h.norm _ _ hm, map_inv₀]
  rw [h3, h4, nnnorm_mul]
  have h5 : 0 < ‖y⁻¹‖₊ := by simpa [pos_iff_ne_zero] using hy
  calc ‖y⁻¹‖₊ * ‖1 - y * y'‖₊ < ‖y⁻¹‖₊ * 1 := by gcongr
    _ = ‖y⁻¹‖₊ := mul_one _

theorem IsValuationMatching.pow (h : IsValuationMatching v M) {x : F} {y : N} (hm : M x y) (n : ℕ) : M (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul _ _ _ _ ih hm

theorem IsValuationMatching.agreeAtLevel_sum (h : IsValuationMatching v M) {ι : Type*} (s : Finset ι) (a : ι → F) (b : ι → N) {r : ℝ≥0} (hr : 0 < r)
    (hl : ∀ i ∈ s, AgreeAtLevel v M r (a i) (b i)) : AgreeAtLevel v M r (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl ⟨by simpa using hr, by simpa using hr⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.add _ _ _ _ _ (hl i (Finset.mem_insert_self _ _))
      (ih fun j hj => hl j (Finset.mem_insert_of_mem hj))

end MatchedPairs
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
