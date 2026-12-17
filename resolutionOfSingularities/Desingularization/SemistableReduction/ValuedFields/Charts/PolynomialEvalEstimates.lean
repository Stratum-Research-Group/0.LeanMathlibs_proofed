import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.NewtonApproximation

variable {Ω : Type u} [Field Ω]

theorem lift_sub {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) :
    ∃ Q : Polynomial S, Q.map S.subtype = P := by
  have : P ∈ Polynomial.lifts S.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hP n⟩, rfl⟩
  exact (Polynomial.mem_lifts P).1 this

theorem map_eval_sub {S : Subring Ω} (Q : Polynomial S) (x : S) :
    (Q.map S.subtype).eval (x : Ω) = ((Q.eval x : S) : Ω) := by
  rw [eval_map]; exact eval₂_at_apply S.subtype x

theorem eval_mem {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a : Ω}
    (ha : a ∈ S) : P.eval a ∈ S := by
  rw [eval_eq_sum_range]; exact S.sum_mem fun i _ => S.mul_mem (hP i) (S.pow_mem ha _)

theorem derivative_eval_mem {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) (i : ℕ) :
    (derivative P).coeff i ∈ S := by
  rw [coeff_derivative]; exact S.mul_mem (hP _) (by exact_mod_cast natCast_mem S (i + 1))

theorem eval_sub_dvd {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a b : Ω}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ q ∈ S, P.eval a - P.eval b = (a - b) * q := by
  obtain ⟨Q, rfl⟩ := lift_sub hP
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (⟨a, ha⟩ : S) ⟨b, hb⟩ Q
  refine ⟨q, q.2, ?_⟩
  have h1 := map_eval_sub Q ⟨a, ha⟩
  have h2 := map_eval_sub Q ⟨b, hb⟩
  simp only at h1 h2
  rw [h1, h2]
  have := congrArg (fun x : S => (x : Ω)) hq
  push_cast at this; exact this

theorem eval_sub_sq_dvd {S : Subring Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S) {a b : Ω}
    (ha : a ∈ S) (hb : b ∈ S) :
    ∃ q ∈ S, P.eval a = P.eval b + (a - b) * (derivative P).eval b + (a - b) ^ 2 * q := by
  obtain ⟨Q, rfl⟩ := lift_sub hP
  obtain ⟨q, hq⟩ := Polynomial.binomExpansion Q ⟨b, hb⟩ (⟨a, ha⟩ - ⟨b, hb⟩)
  refine ⟨q, q.2, ?_⟩
  have h1 := map_eval_sub Q ⟨a, ha⟩
  have h2 := map_eval_sub Q ⟨b, hb⟩
  have h3 := map_eval_sub (derivative Q) ⟨b, hb⟩
  simp only at h1 h2 h3
  rw [derivative_map, h1, h2, h3]
  have h4 : (⟨a, ha⟩ : S) = ⟨b, hb⟩ + (⟨a, ha⟩ - ⟨b, hb⟩) := by ring
  have := congrArg (fun x : S => (x : Ω)) hq
  rw [← h4] at this; push_cast at this; rw [this]; ring

theorem modByMonic_mem {S : Subring Ω} {P G : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ S)
    (hG : ∀ i, G.coeff i ∈ S) (hm : G.Monic) :
    (∀ i, (P %ₘ G).coeff i ∈ S) ∧ ∀ i, (P /ₘ G).coeff i ∈ S := by
  obtain ⟨QP, rfl⟩ := lift_sub hP
  have hl : G ∈ Polynomial.lifts S.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨QG, rfl, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  rw [← map_modByMonic _ hQm, ← map_divByMonic _ hQm]
  exact ⟨fun i => by rw [coeff_map]; exact Subtype.prop _,
    fun i => by rw [coeff_map]; exact Subtype.prop _⟩

theorem eq_one_of_mul_eq_one {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 ∧ y = 1 := by
  refine ⟨le_antisymm hx ?_, le_antisymm hy ?_⟩
  · calc (1 : ℝ≥0) = x * y := h.symm
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ = x := mul_one x
  · calc (1 : ℝ≥0) = x * y := h.symm
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right hx zero_le
      _ = y := one_mul y

theorem restrict_apply {k : Type u} [Field k] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (E : IntermediateField k Ω) (x : E) : restrict w E x = w (x : Ω) := rfl

theorem coe_aeval {k : Type u} [Field k] [Algebra k Ω] (E : IntermediateField k Ω) {m : ℕ}
    (W : Fin m → E) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : E) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P :=
  MvPolynomial.comp_aeval_apply (f := W) E.val P

theorem prod_sub_lt {w : Valuation Ω ℝ≥0} {ι : Type*} (s : Finset ι) {f g : ι → Ω}
    (hf : ∀ i ∈ s, w (f i) ≤ 1) (hg : ∀ i ∈ s, w (g i) ≤ 1) (hfg : ∀ i ∈ s, w (f i - g i) < 1) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    have hG : w (∏ i ∈ s, g i) ≤ 1 := by
      rw [map_prod]; exact Finset.prod_le_one' fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hf a (Finset.mem_insert_self a s)))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hG) (hfg a (Finset.mem_insert_self a s))

theorem mvPolynomial_eval_sub_lt {k : Type u} [Field k] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {m : ℕ}
    {W c : Fin m → Ω}
    (hW : ∀ i, w (W i) ≤ 1) (hc : ∀ i, w (c i) ≤ 1) (hWc : ∀ i, w (W i - c i) < 1)
    (P : MvPolynomial (Fin m) k) (hP : ∀ d, w (algebraMap k Ω (P.coeff d)) ≤ 1) :
    w (MvPolynomial.aeval W P - MvPolynomial.aeval c P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' (hP d)) ?_
  have hpow : ∀ i, w (W i ^ d i - c i ^ d i) < 1 := fun i => by
    have := prod_sub_lt (w := w) (Finset.range (d i)) (f := fun _ => W i) (g := fun _ => c i)
      (fun _ _ => hW i) (fun _ _ => hc i) (fun _ _ => hWc i)
    simpa only [Finset.prod_const, Finset.card_range] using this
  exact prod_sub_lt _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hW i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hc i) _) (fun i _ => hpow i)

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.NewtonApproximation
