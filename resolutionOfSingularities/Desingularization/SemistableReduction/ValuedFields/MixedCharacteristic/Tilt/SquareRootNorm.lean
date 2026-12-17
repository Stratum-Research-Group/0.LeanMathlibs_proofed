import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.TiltFractionField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

section
variable (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def tiltToQuotient : ℝ≥0 := NNReal.sqrt (w (p : Ω))

theorem sqrtNormP_sq : tiltToQuotient p w ^ 2 = w (p : Ω) := NNReal.sq_sqrt _

variable {p w}

theorem sq_le_iff {t : ℝ≥0} : t ^ 2 ≤ w (p : Ω) ↔ t ≤ tiltToQuotient p w := NNReal.le_sqrt_iff_sq_le.symm

theorem sqrtNormP_eq {ρ : ℝ≥0} (h : ρ ^ 2 = w (p : Ω)) : ρ = tiltToQuotient p w := by
  rw [tiltToQuotient, ← h, NNReal.sqrt_sq]

variable [MixedCharValuedField p w]

theorem sqrtNormP_lt_one : tiltToQuotient p w < 1 := by
  have h : tiltToQuotient p w ^ 2 < 1 := by rw [sqrtNormP_sq]; exact MixedCharValuedField.wp_lt
  exact (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 h

theorem sqrtNormP_pos : 0 < tiltToQuotient p w := by
  rw [pos_iff_ne_zero]
  intro h
  have := sqrtNormP_sq p w
  rw [h] at this
  exact MixedCharValuedField.wp_ne (p := p) (w := w) (by simpa using this.symm)

theorem norm_p_le_sqrtNormP : w (p : Ω) ≤ tiltToQuotient p w := by
  rw [← sqrtNormP_sq p w]
  exact pow_le_of_le_one zero_le sqrtNormP_lt_one.le two_ne_zero

end

variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} [Fact p.Prime] [MixedCharValuedField p w]

theorem norm_pow_sub_pow_le {a b : Ω} (hb : w b ≤ 1) {t : ℝ≥0} (ht : t ≤ 1)
    (h : w (a - b) ≤ t) : w (a ^ p - b ^ p) ≤ max (t ^ p) (w (p : Ω) * t) := by
  let B : integers w := ⟨b, hb⟩
  let e : integers w := ⟨a - b, h.trans ht⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) B e
  have hr' := congrArg (fun x : integers w => (x : Ω)) hr
  simp only [B, e, Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast] at hr'
  rw [add_sub_cancel] at hr'
  have : a ^ p - b ^ p = (a - b) ^ p + (p : Ω) * b * (a - b) * (r : Ω) := by rw [hr']; ring
  rw [this]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le h p
  · rw [map_mul, map_mul, map_mul]
    calc w (p : Ω) * w b * w (a - b) * w (r : Ω) ≤ w (p : Ω) * 1 * t * 1 := by
          gcongr
          exact r.2
      _ = w (p : Ω) * t := by ring

theorem norm_pow_sub_pow_le_norm_p {a b : Ω} (hb : w b ≤ 1) (h : w (a - b) ≤ tiltToQuotient p w) :
    w (a ^ p - b ^ p) ≤ w (p : Ω) := by
  refine (norm_pow_sub_pow_le hb sqrtNormP_lt_one.le h).trans (max_le ?_ ?_)
  · rw [← sqrtNormP_sq p w]
    exact pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Fact.out : p.Prime).two_le
  · exact mul_le_of_le_one_right zero_le sqrtNormP_lt_one.le

theorem norm_pow_sub_pow_le_sqrtNormP {a b : Ω} (hb : w b ≤ 1) (h : w (a - b) ≤ tiltToQuotient p w) :
    w (a ^ p - b ^ p) ≤ tiltToQuotient p w := (norm_pow_sub_pow_le_norm_p hb h).trans norm_p_le_sqrtNormP

@[simp] theorem rootComponent_apply_zero (n : ℕ) : tiltPthRoot n (0 : tiltIntegers p w) = 0 := by
  have := rootComponent_add n (0 : tiltIntegers p w) 0
  rw [add_zero] at this
  exact left_eq_add.1 this

@[simp] theorem rootComponent_one (n : ℕ) : tiltPthRoot n (1 : tiltIntegers p w) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tiltPthRoot, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, map_one]

theorem rootComponent_apply_pow (n j : ℕ) (x : tiltIntegers p w) : tiltPthRoot n (x ^ j) = tiltPthRoot n x ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, rootComponent_mul, ih, pow_succ]

@[simp] theorem root_apply_zero (n : ℕ) : pthRoot n (0 : tiltIntegers p w) = 0 := by rw [pthRoot, rootComponent_apply_zero, sharpInteger_zero]

@[simp] theorem root_one (n : ℕ) : pthRoot n (1 : tiltIntegers p w) = 1 := by rw [pthRoot, rootComponent_one, map_one]

theorem root_pow_apply (n j : ℕ) (x : tiltIntegers p w) : pthRoot n (x ^ j) = pthRoot n x ^ j := by
  rw [pthRoot, rootComponent_apply_pow, map_pow]; rfl

theorem root_rootComponent (m n : ℕ) (x : tiltIntegers p w) : pthRoot m (tiltPthRoot n x) = pthRoot (m + n) x := by
  rw [pthRoot, rootComponent_rootComponent]; rfl

theorem norm_root_le_one (n : ℕ) (x : tiltIntegers p w) : w (pthRoot n x : Ω) ≤ 1 := (pthRoot n x).2

theorem root_neg_le (n : ℕ) (x : tiltIntegers p w) : w ((pthRoot n (-x) : Ω) + (pthRoot n x : Ω)) ≤ w (p : Ω) := by
  have := root_add_le n (-x) x
  rw [neg_add_cancel, root_apply_zero] at this
  rwa [ZeroMemClass.coe_zero, zero_sub, Valuation.map_neg] at this

theorem root_sub_le (n : ℕ) (x y : tiltIntegers p w) :
    w ((pthRoot n (x - y) : Ω) - ((pthRoot n x : Ω) - (pthRoot n y : Ω))) ≤ w (p : Ω) := by
  have := root_add_le n (x - y) y
  rw [sub_add_cancel] at this
  rw [← Valuation.map_neg]
  convert this using 2
  ring

theorem norm_root_le_iff_pow (n : ℕ) (z : tiltIntegers p w) (t : ℝ≥0) : w (pthRoot n z : Ω) ≤ t ↔ tiltValuation p w z ≤ t ^ p ^ n := by
  rw [← valuation_root_pow n z]
  exact (pow_le_pow_iff_left₀ zero_le zero_le (p_pow_ne_zero n)).symm

theorem norm_root_sub_le_iff (n : ℕ) (x y : tiltIntegers p w) :
    w ((pthRoot n x : Ω) - (pthRoot n y : Ω)) ≤ tiltToQuotient p w ↔ tiltValuation p w (x - y) ≤ tiltToQuotient p w ^ p ^ n := by
  rw [← norm_root_le_iff_pow]
  have h := (root_sub_le n x y).trans norm_p_le_sqrtNormP
  constructor
  · intro h1
    have : (pthRoot n (x - y) : Ω) = ((pthRoot n (x - y) : Ω) - ((pthRoot n x : Ω) - (pthRoot n y : Ω))) +
      ((pthRoot n x : Ω) - (pthRoot n y : Ω)) := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le h h1)
  · intro h1
    have : (pthRoot n x : Ω) - (pthRoot n y : Ω) = (pthRoot n (x - y) : Ω) -
      ((pthRoot n (x - y) : Ω) - ((pthRoot n x : Ω) - (pthRoot n y : Ω))) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le h1 h)

theorem exists_sqrtNormP_pow_lt {ε : ℝ≥0} (hε : 0 < ε) : ∃ n : ℕ, tiltToQuotient p w ^ p ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (sqrtNormP_lt_one (p := p) (w := w))
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

theorem eq_of_forall_half {x y : tiltIntegers p w}
    (h : ∀ M, ∃ N ≥ M, w ((pthRoot N x : Ω) - (pthRoot N y : Ω)) ≤ tiltToQuotient p w) : x = y := by
  rw [← sub_eq_zero, ← tiltValuation_eq_zero]
  by_contra hne
  obtain ⟨n, hn⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w) (pos_iff_ne_zero.2 hne)
  obtain ⟨N, hN, h1⟩ := h n
  have h2 := (norm_root_sub_le_iff N x y).1 h1
  have h3 : tiltToQuotient p w ^ p ^ N ≤ tiltToQuotient p w ^ p ^ n :=
    pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hN)
  exact absurd (h2.trans h3) (not_le.2 hn)

theorem exists_of_seq_half (a : ℕ → Ω) (ha : ∀ N, w (a N) ≤ 1)
    (h : ∀ N, w (a (N + 1) ^ p - a N) ≤ tiltToQuotient p w) :
    ∃ z : tiltIntegers p w, ∀ N, w ((pthRoot N z : Ω) - a N) ≤ tiltToQuotient p w := by
  let c : ℕ → integers w := fun N => ⟨a (N + 1) ^ p, w.integer.pow_mem (ha (N + 1)) p⟩
  have hc : ∀ N, Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (c (N + 1)) ^ p =
      Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (c N) := fun N => by
    rw [← map_pow, Ideal.Quotient.eq, mem_span_p]
    exact norm_pow_sub_pow_le_norm_p (ha _) (h (N + 1))
  let z : tiltIntegers p w := ⟨fun N => Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (c N), hc⟩
  refine ⟨z, fun N => ?_⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (pthRoot N z) =
      Ideal.Quotient.mk (Ideal.span {(p : integers w)}) (c N) := mk_root N z
  rw [Ideal.Quotient.eq, mem_span_p] at h1
  have h2 : w ((pthRoot N z : Ω) - a (N + 1) ^ p) ≤ tiltToQuotient p w := le_trans h1 norm_p_le_sqrtNormP
  have : (pthRoot N z : Ω) - a N = ((pthRoot N z : Ω) - a (N + 1) ^ p) + (a (N + 1) ^ p - a N) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le h2 (h N))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
