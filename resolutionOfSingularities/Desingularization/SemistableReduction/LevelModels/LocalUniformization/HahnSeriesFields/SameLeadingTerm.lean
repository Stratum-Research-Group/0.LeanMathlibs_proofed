import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction

open Polynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LeadingTerms

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

def SameLeadingTerm (x y : F) : Prop := (x = 0 ∧ y = 0) ∨ ‖y - x‖ < ‖x‖

lemma norm_add_lt_of_lt {a b : F} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

lemma norm_add_le_of_le {a b : F} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

lemma SameLeadingTerm.norm_eq {x y : F} (h : SameLeadingTerm x y) : ‖y‖ = ‖x‖ := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · apply le_antisymm
    · have := norm_add_le_of_le (a := y - x) (b := x) h.le le_rfl
      simpa using this
    · by_contra hc
      push Not at hc
      have h2 : ‖-(y - x)‖ < ‖x‖ := by rwa [norm_neg]
      have := norm_add_lt_of_lt h2 hc
      simp at this

lemma SameLeadingTerm.symm {x y : F} (h : SameLeadingTerm x y) : SameLeadingTerm y x := by
  have := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, rfl⟩
  · right; rwa [norm_sub_rev, this]

lemma SameLeadingTerm.norm_sub_lt {x y : F} (h : SameLeadingTerm x y) (hx : x ≠ 0) : ‖y - x‖ < ‖x‖ :=
  h.resolve_left fun h => hx h.1

lemma SameLeadingTerm.norm_sub_lt_of_norm_le {x y : F} (h : SameLeadingTerm x y) {r : ℝ} (hr : 0 < r) (hx : ‖x‖ ≤ r) : ‖y - x‖ < r := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simpa using hr
  · exact h.trans_le hx

lemma SameLeadingTerm.mul {a a' b b' : F} (h : SameLeadingTerm a a') (k : SameLeadingTerm b b') : SameLeadingTerm (a * b) (a' * b') := by
  have e := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · left; simp
  rcases k with ⟨rfl, rfl⟩ | k
  · left; simp
  right
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have hb : 0 < ‖b‖ := (norm_nonneg _).trans_lt k
  have : a' * b' - a * b = a' * (b' - b) + (a' - a) * b := by ring
  rw [this]
  apply norm_add_lt_of_lt
  · rw [norm_mul, norm_mul, e]; exact mul_lt_mul_of_pos_left k ha
  · rw [norm_mul, norm_mul]; exact mul_lt_mul_of_pos_right h hb

lemma SameLeadingTerm.inv {a a' : F} (h : SameLeadingTerm a a') : SameLeadingTerm a⁻¹ a'⁻¹ := by
  have e := h.norm_eq
  rcases h with ⟨rfl, rfl⟩ | h
  · left; simp
  right
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
  have h0 : a ≠ 0 := norm_pos_iff.mp ha
  have h1 : a' ≠ 0 := norm_pos_iff.mp (e ▸ ha)
  have : a'⁻¹ - a⁻¹ = (a - a') * a'⁻¹ * a⁻¹ := by field_simp
  rw [this, norm_mul, norm_mul, norm_inv, norm_inv, e, norm_sub_rev]
  have : ‖a' - a‖ * ‖a‖⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one ha]
  exact mul_lt_of_lt_one_left (inv_pos.mpr ha) this

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_of_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma norm_coeff_mul_pow_le_norm_eval (b : F) (s : Multiset F) (hs : ∀ t ∈ s, ‖b‖ ≤ ‖t - b‖) (k : ℕ) :
    ‖((s.map fun t => X - C t).prod).coeff k‖ * ‖b‖ ^ k ≤
      ‖((s.map fun t => X - C t).prod).eval b‖ := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · simp [coeff_one]
  | cons t s ih =>
    have ih' := ih fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    have h1 := hs t (Multiset.mem_cons_self _ _)
    have h2 : ‖t‖ ≤ ‖t - b‖ := by
      have := norm_add_le_of_le (a := t - b) (b := b) le_rfl h1
      simpa using this
    rw [Multiset.map_cons, Multiset.prod_cons]
    set q := (s.map fun t => X - C t).prod
    rw [eval_mul, norm_mul, eval_sub, eval_X, eval_C, norm_sub_rev b t]
    rcases k with _ | k
    · have := ih' 0
      simp only [pow_zero, mul_one] at this ⊢
      rw [mul_coeff_zero, norm_mul]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_neg]
      gcongr
    · rw [← norm_pow, ← norm_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      have : (q.coeff k - t * q.coeff (k + 1)) * b ^ (k + 1) =
          b * (q.coeff k * b ^ k) + (-t) * (q.coeff (k + 1) * b ^ (k + 1)) := by ring
      rw [this]
      apply norm_add_le_of_le
      · rw [norm_mul, norm_mul, norm_pow]
        have := ih' k
        gcongr
      · rw [norm_mul, norm_mul, norm_pow, norm_neg]
        have := ih' (k + 1)
        gcongr

lemma exists_root_sameLeadingTerm_of_coeff [IsAlgClosed F] (f f' : F[X]) (hm : f'.Monic) (h : ∀ i, SameLeadingTerm (f.coeff i) (f'.coeff i))
    (b : F) (hb : f.eval b = 0) : ∃ b', f'.eval b' = 0 ∧ SameLeadingTerm b b' := by
  by_cases h0 : b = 0
  · subst h0
    refine ⟨0, ?_, Or.inl ⟨rfl, rfl⟩⟩
    have := (h 0).norm_eq
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, hb] at this
    simpa using this
  by_contra hc
  push Not at hc
  have hc' : ∀ t, f'.eval t = 0 → ‖b‖ ≤ ‖t - b‖ := fun t ht => by
    by_contra hh
    exact hc t ht (Or.inr (not_le.mp hh))
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr h0
  have hne : 0 < ‖f'.eval b‖ := by
    rw [norm_pos_iff]; intro hh
    have := hc' b hh
    simp at this
    exact h0 this
  have hprod : (f'.roots.map fun t => X - C t).prod = f' :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hco := norm_coeff_mul_pow_le_norm_eval b f'.roots fun t ht => hc' t (isRoot_of_mem_roots ht)
  rw [hprod] at hco
  have e : f'.eval b = (f - f').eval b * (-1) := by simp [hb]
  have : ‖(f - f').eval b‖ < ‖f'.eval b‖ := by
    rw [eval_eq_sum, Polynomial.sum]
    refine norm_sum_lt _ _ hne fun i _ => ?_
    rw [coeff_sub, norm_mul, norm_pow]
    rcases (h i).symm with ⟨h1, h2⟩ | h1
    · simpa [h1, h2] using hne
    · exact (mul_lt_mul_of_pos_right h1 (pow_pos hb0 i)).trans_le (hco i)
  simp [hb] at this

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LeadingTerms
