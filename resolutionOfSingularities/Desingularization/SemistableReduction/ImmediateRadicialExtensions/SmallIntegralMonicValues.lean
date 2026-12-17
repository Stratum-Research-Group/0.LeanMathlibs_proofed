import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonicRelationInverses
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {E : Subfield M} {θ : M}

def HasSmallIntegralMonicValue (E : Subfield M) (θ : M) (n : ℕ) : Prop :=
  ∃ c : Fin n → M, (∀ i, c i ∈ integerRing E) ∧ ‖θ ^ n + ∑ i, c i * θ ^ (i : ℕ)‖ < 1

theorem not_hasSmallIntegralMonicValue_zero : ¬ HasSmallIntegralMonicValue E θ 0 := by
  rintro ⟨c, -, hc⟩
  simp at hc

theorem norm_le_norm_sum_pow_of_minimal (hθ : ‖θ‖ ≤ 1) {r : ℕ} (hmin : ∀ m < r, ¬ HasSmallIntegralMonicValue E θ m) :
    ∀ n ≤ r, ∀ b : Fin n → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖ := by
  intro n
  induction n with
  | zero => intro _ b _ i; exact i.elim0
  | succ m ih =>
    intro hm b hb
    set S := ∑ j : Fin m, b j.castSucc * θ ^ (j : ℕ) with hS
    have hIH : ∀ j : Fin m, ‖b j.castSucc‖ ≤ ‖S‖ :=
      ih (Nat.le_of_succ_le hm) (fun j => b j.castSucc) (fun j => hb _)
    set a := b (Fin.last m) with ha
    have hsum : ∑ j, b j * θ ^ (j : ℕ) = S + a * θ ^ m := by
      rw [Fin.sum_univ_castSucc]
      simp [hS, ha]
    have key : max ‖S‖ ‖a‖ ≤ ‖S + a * θ ^ m‖ := by
      have hθm : ‖a * θ ^ m‖ ≤ ‖a‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hθ)
      rcases lt_or_ge ‖a‖ ‖S‖ with hlt | hge
      · have hne : ‖S‖ ≠ ‖a * θ ^ m‖ := (hθm.trans_lt hlt).ne'
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left (hθm.trans hlt.le),
          max_eq_left hlt.le]
      · by_cases ha0 : a = 0
        · rw [ha0, zero_mul, add_zero, norm_zero, max_eq_left (norm_nonneg _)]
        have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
        have hng := hmin m (Nat.lt_of_succ_le hm)
        have hc : ∀ j : Fin m, b j.castSucc / a ∈ integerRing E := fun j =>
          ⟨E.div_mem (hb _) (hb _), by
            rw [norm_div, div_le_one hapos]; exact (hIH j).trans hge⟩
        have hnot : ¬ ‖θ ^ m + ∑ j : Fin m, b j.castSucc / a * θ ^ (j : ℕ)‖ < 1 :=
          fun h => hng ⟨_, hc, h⟩
        have e : θ ^ m + ∑ j : Fin m, b j.castSucc / a * θ ^ (j : ℕ) = a⁻¹ * (S + a * θ ^ m) := by
          rw [hS, mul_add, Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [e, norm_mul, norm_inv, not_lt, le_inv_mul_iff₀ hapos, mul_one] at hnot
        exact max_le (hge.trans hnot) hnot
    rw [hsum]
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (le_max_right _ _).trans key
    · exact ((hIH j).trans (le_max_left _ _)).trans key

theorem norm_coeff_le_norm_eval {r : ℕ}
    (hon : ∀ b : Fin r → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖)
    {f : M[X]} (hf : f.natDegree < r) (hfE : ∀ i, f.coeff i ∈ E) :
    ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖ := by
  intro i
  rcases lt_or_ge i r with hi | hi
  · have := hon (fun j => f.coeff j) (fun j => hfE j) ⟨i, hi⟩
    rw [eval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range (fun j => f.coeff j * θ ^ j) r]
    exact this
  · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi), norm_zero]
    exact norm_nonneg _

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
