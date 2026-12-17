import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.Charts.NewtonLemma

variable {Ω : Type u} [Field Ω]

theorem exists_map_subtype_eq_of_coeff_mem {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) :
    ∃ Q : Polynomial S, Q.map S.subtype = P := by
  have : P ∈ Polynomial.lifts S.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hP n⟩, rfl⟩
  exact (Polynomial.mem_lifts P).1 this

theorem eval_map_subtype_coe {S : Subring Ω} (Q : Polynomial S) (x : S) :
    (Q.map S.subtype).eval (x : Ω) = ((Q.eval x : S) : Ω) := by
  rw [eval_map]; exact eval₂_at_apply S.subtype x

theorem eval_mem_subring {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a : Ω}
    (ha : a ∈ S) : P.eval a ∈ S := by
  rw [eval_eq_sum_range]; exact S.sum_mem fun i _ => S.mul_mem (hP i) (S.pow_mem ha _)

theorem derivative_coeff_mem_subring {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) (i : ℕ) :
    (derivative P).coeff i ∈ S := by
  rw [coeff_derivative]; exact S.mul_mem (hP _) (by exact_mod_cast natCast_mem S (i + 1))

theorem exists_eval_sub_eq_mul_subring {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a b : Ω}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ q ∈ S, P.eval a - P.eval b = (a - b) * q := by
  obtain ⟨Q, rfl⟩ := exists_map_subtype_eq_of_coeff_mem hP
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (⟨a, ha⟩ : S) ⟨b, hb⟩ Q
  refine ⟨q, q.2, ?_⟩
  have h1 := eval_map_subtype_coe Q ⟨a, ha⟩
  have h2 := eval_map_subtype_coe Q ⟨b, hb⟩
  simp only at h1 h2
  rw [h1, h2]
  have := congrArg (fun x : S => (x : Ω)) hq
  push_cast at this; exact this

theorem exists_eval_eq_add_derivative_add_sq_mul_subring {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a b : Ω}
    (ha : a ∈ S) (hb : b ∈ S) :
    ∃ q ∈ S, P.eval a = P.eval b + (a - b) * (derivative P).eval b + (a - b) ^ 2 * q := by
  obtain ⟨Q, rfl⟩ := exists_map_subtype_eq_of_coeff_mem hP
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion Q ⟨b, hb⟩ (⟨a, ha⟩ - ⟨b, hb⟩)
  refine ⟨q, q.2, ?_⟩
  have h1 := eval_map_subtype_coe Q ⟨a, ha⟩
  have h2 := eval_map_subtype_coe Q ⟨b, hb⟩
  have h3 := eval_map_subtype_coe (derivative Q) ⟨b, hb⟩
  simp only at h1 h2 h3
  rw [derivative_map, h1, h2, h3]
  have h4 : (⟨a, ha⟩ : S) = ⟨b, hb⟩ + (⟨a, ha⟩ - ⟨b, hb⟩) := by ring
  have := congrArg (fun x : S => (x : Ω)) hq
  rw [← h4] at this; push_cast at this; rw [this]; ring

theorem modByMonic_divByMonic_coeff_mem {S : Subring Ω} {P G : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S)
    (hG : ∀ i, G.coeff i ∈ S) (hm : G.Monic) :
    (∀ i, (P %ₘ G).coeff i ∈ S) ∧ ∀ i, (P /ₘ G).coeff i ∈ S := by
  obtain ⟨QP, rfl⟩ := exists_map_subtype_eq_of_coeff_mem hP
  have hl : G ∈ Polynomial.lifts S.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨QG, rfl, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  rw [← map_modByMonic _ hQm, ← map_divByMonic _ hQm]
  exact ⟨fun i => by rw [coeff_map]; exact Subtype.prop _,
    fun i => by rw [coeff_map]; exact Subtype.prop _⟩

theorem eq_one_and_eq_one_of_mul_eq_one {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) :
    x = 1 ∧ y = 1 := by
  refine ⟨le_antisymm hx ?_, le_antisymm hy ?_⟩
  · calc (1 : ℝ≥0) = x * y := h.symm
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ = x := mul_one x
  · calc (1 : ℝ≥0) = x * y := h.symm
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right hx zero_le
      _ = y := one_mul y

theorem restr_apply {k : Type u} [Field k] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (E : IntermediateField k Ω) (x : E) : Desingularization.restrict w E x = w (x : Ω) := rfl

theorem coe_mvPolynomial_aeval {k : Type u} [Field k] [Algebra k Ω] (E : IntermediateField k Ω) {m : ℕ}
    (W : Fin m → E) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : E) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P :=
  MvPolynomial.comp_aeval_apply (f := W) E.val P

theorem valuation_aeval_sub_lt_one {k : Type u} [Field k] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {m : ℕ} {W c : Fin m → Ω}
    (hW : ∀ i, w (W i) ≤ 1) (hc : ∀ i, w (c i) ≤ 1) (hWc : ∀ i, w (W i - c i) < 1)
    (P : MvPolynomial (Fin m) k) :
    w (MvPolynomial.aeval W P) ≤ 1 ∧ w (MvPolynomial.aeval c P) ≤ 1 ∧
      w (MvPolynomial.aeval W P - MvPolynomial.aeval c P) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, sub_self, map_zero]
    by_cases ha : a = 0
    · simp [ha]
    · rw [hw a ha]; exact ⟨le_rfl, le_rfl, zero_lt_one⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨(Valuation.map_add _ _ _).trans (max_le hp.1 hq.1),
      (Valuation.map_add _ _ _).trans (max_le hp.2.1 hq.2.1), ?_⟩
    rw [add_sub_add_comm]; exact Valuation.map_add_lt _ hp.2.2 hq.2.2
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨mul_le_one' hp.1 (hW n), mul_le_one' hp.2.1 (hc n), ?_⟩
    have : MvPolynomial.aeval W p * W n - MvPolynomial.aeval c p * c n =
        (MvPolynomial.aeval W p - MvPolynomial.aeval c p) * W n +
          MvPolynomial.aeval c p * (W n - c n) := by ring
    rw [this]
    exact Valuation.map_add_lt _
      (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hW n)) hp.2.2)
      (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hp.2.1) (hWc n))

end Desingularization.SemistableReduction.Charts.NewtonLemma
