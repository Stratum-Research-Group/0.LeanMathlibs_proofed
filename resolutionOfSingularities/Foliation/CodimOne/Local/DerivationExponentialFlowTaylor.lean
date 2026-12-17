import Foliation.CodimOne.Local.DerivationExponentialFlow

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.Local

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [Fintype σ]
variable {D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)} {v : σ}

noncomputable def expFlowHom (hD : D (X v) = 1) : MvPowerSeries σ K →+* MvPowerSeries σ K where
  toFun := expFlow D v
  map_one' := expFlow_one hD
  map_mul' := expFlow_mul hD
  map_zero' := by
    have := expFlow_add hD (0 : MvPowerSeries σ K) 0
    rw [add_zero] at this
    linear_combination -this
  map_add' := expFlow_add hD

theorem expFlowHom_apply (hD : D (X v) = 1) (f : MvPowerSeries σ K) : expFlowHom hD f = expFlow D v f := rfl

omit [CharZero k] in
theorem mem_span_X_pow_iff (N : ℕ) (g : MvPowerSeries σ K) :
    g ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N ↔ ∃ a, g = X v ^ N * a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩

theorem mem_span_X_pow_succ_of_derivation_mem (hD : D (X v) = 1) : ∀ (N : ℕ) (g : MvPowerSeries σ K),
    g ∈ Ideal.span {(X v : MvPowerSeries σ K)} → D g ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N →
    g ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ (N + 1) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  intro N
  induction N with
  | zero => intro g hg _; simpa using hg
  | succ N ih =>
    intro g hg hDg
    have hDg' : D g ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N :=
      Ideal.pow_le_pow_right (Nat.le_succ N) hDg
    obtain ⟨h, hh⟩ := (mem_span_X_pow_iff _ _).mp (ih g hg hDg')
    obtain ⟨a, ha⟩ := (mem_span_X_pow_iff _ _).mp hDg
    rw [hh, D.leibniz, D.leibniz_pow, hD] at ha
    simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one, Nat.add_sub_cancel] at ha
    have hfac : X v ^ N * (((N + 1 : ℕ) : MvPowerSeries σ K) * h - X v * (a - D h)) = 0 := by
      linear_combination ha
    have hne : X v ^ N ≠ 0 := pow_ne_zero _ (mvPowerSeries_X_ne_zero (K := K) (v := v))
    have h2 := (mul_eq_zero.mp hfac).resolve_left hne
    have hn : ((N + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have e2 : (C (((N + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * ((N + 1 : ℕ) : MvPowerSeries σ K) = 1 := by
      rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul, inv_mul_cancel₀ hn, map_one]
    have hh2 : h = X v * (C (((N + 1 : ℕ) : K)⁻¹) * (a - D h)) := by
      linear_combination (C (((N + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * h2 - h * e2
    rw [mem_span_X_pow_iff]
    refine ⟨C (((N + 1 : ℕ) : K)⁻¹) * (a - D h), ?_⟩
    rw [hh]; conv_lhs => rw [hh2]
    ring

noncomputable def taylorTerm (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (v : σ) (j : ℕ)
    (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  algebraMap K (MvPowerSeries σ K) ((Nat.factorial j : K))⁻¹ * expFlow D v ((⇑D)^[j] f) * X v ^ j

omit [CharZero k] in
theorem mvPowerSeries_algebraMap_eq_C (c : K) : algebraMap K (MvPowerSeries σ K) c = C c := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem derivation_taylorTerm_zero (hD : D (X v) = 1) (f : MvPowerSeries σ K) : D (taylorTerm D v 0 f) = 0 := by
  unfold taylorTerm
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, _root_.one_mul, pow_zero, _root_.mul_one,
    Function.iterate_zero, id_eq]
  exact derivation_expFlow_eq_zero hD f

theorem derivation_taylorTerm_succ (hD : D (X v) = 1) (j : ℕ) (f : MvPowerSeries σ K) :
    D (taylorTerm D v (j + 1) f) = taylorTerm D v j (D f) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  unfold taylorTerm
  rw [mvPowerSeries_algebraMap_eq_C, mvPowerSeries_algebraMap_eq_C, D.leibniz, derivation_C_inv_factorial_mul, derivation_expFlow_eq_zero hD, MulZeroClass.mul_zero, smul_zero, add_zero,
    D.leibniz_pow, hD, Function.iterate_succ_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one, Nat.add_sub_cancel]
  have hf : ((Nat.factorial (j + 1) : K))⁻¹ * ((j + 1 : ℕ) : K) = ((Nat.factorial j : K))⁻¹ := by
    rw [Nat.factorial_succ]; push_cast
    have : (j + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have : (Nat.factorial j : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
  have hC : (C ((Nat.factorial (j + 1) : K)⁻¹) : MvPowerSeries σ K) * ((j + 1 : ℕ) : MvPowerSeries σ K) =
      C ((Nat.factorial j : K)⁻¹) := by
    rw [← hf, map_mul, map_natCast]
  linear_combination (expFlow D v ((⇑D)^[j] (D f)) * X v ^ j) * hC

theorem derivation_sum_taylorTerm (hD : D (X v) = 1) (f : MvPowerSeries σ K) (N : ℕ) :
    D (∑ j ∈ Finset.range (N + 1), taylorTerm D v j f) = ∑ j ∈ Finset.range N, taylorTerm D v j (D f) := by
  rw [map_sum, Finset.sum_range_succ', derivation_taylorTerm_zero hD, add_zero]
  exact Finset.sum_congr rfl fun j _ => derivation_taylorTerm_succ hD j f

theorem expFlow_taylorTerm_succ (hD : D (X v) = 1) (j : ℕ) (f : MvPowerSeries σ K) : expFlow D v (taylorTerm D v (j + 1) f) = 0 := by
  unfold taylorTerm
  rw [← expFlowHom_apply hD, map_mul, map_pow, show expFlowHom hD (X v) = 0 from expFlow_X hD, zero_pow (Nat.succ_ne_zero j),
    MulZeroClass.mul_zero]

theorem expFlow_taylorTerm_zero (hD : D (X v) = 1) (f : MvPowerSeries σ K) : expFlow D v (taylorTerm D v 0 f) = expFlow D v f := by
  unfold taylorTerm
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, _root_.one_mul, pow_zero, _root_.mul_one,
    Function.iterate_zero, id_eq]
  exact expFlow_of_derivation_eq_zero hD (derivation_expFlow_eq_zero hD f)

theorem sub_sum_taylorTerm_mem_span_X_pow (hD : D (X v) = 1) : ∀ (N : ℕ) (f : MvPowerSeries σ K),
    f - ∑ j ∈ Finset.range N, taylorTerm D v j f ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N := by
  intro N
  induction N with
  | zero => intro f; simp
  | succ N ih =>
    intro f
    apply mem_span_X_pow_succ_of_derivation_mem hD
    · rw [← expFlow_eq_zero_iff hD, ← expFlowHom_apply hD, map_sub, map_sum, expFlowHom_apply hD, Finset.sum_range_succ',
        expFlowHom_apply hD]
      simp only [expFlowHom_apply hD, expFlow_taylorTerm_succ hD, Finset.sum_const_zero, zero_add, expFlow_taylorTerm_zero hD, sub_self]
    · rw [map_sub, derivation_sum_taylorTerm hD]
      exact ih (D f)

theorem taylorExpansion_unique (hD : D (X v) = 1) : ∀ (j : ℕ) (a : ℕ → MvPowerSeries σ K), (∀ i, D (a i) = 0) →
    (∀ N : ℕ, ∑ i ∈ Finset.range N, a i * X v ^ i ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N) → a j = 0 := by
  have h0 : ∀ (a : ℕ → MvPowerSeries σ K), (∀ i, D (a i) = 0) →
      (∀ N : ℕ, ∑ i ∈ Finset.range N, a i * X v ^ i ∈ Ideal.span {(X v : MvPowerSeries σ K)} ^ N) → a 0 = 0 := by
    intro a hker hsum
    have := hsum 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, _root_.mul_one, pow_one] at this
    exact eq_zero_of_derivation_eq_zero_of_mem_span_X hD (hker 0) this
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro a hker hsum
    have ha0 := h0 a hker hsum
    apply ih (fun i => a (i + 1)) (fun i => hker (i + 1))
    intro N
    have hN := hsum (N + 1)
    rw [Finset.sum_range_succ', ha0, MulZeroClass.zero_mul, add_zero] at hN
    obtain ⟨b, hb⟩ := (mem_span_X_pow_iff _ _).mp hN
    rw [mem_span_X_pow_iff]
    refine ⟨b, ?_⟩
    have hne : (X v : MvPowerSeries σ K) ≠ 0 := mvPowerSeries_X_ne_zero
    apply mul_left_cancel₀ hne
    rw [Finset.mul_sum]
    have e : ∑ i ∈ Finset.range N, X v * (a (i + 1) * X v ^ i) = ∑ i ∈ Finset.range N, a (i + 1) * X v ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e, hb]; ring

omit [CharZero k] in

noncomputable def logCoordIterCoeff (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (b : MvPowerSeries σ K) :
    ℕ → MvPowerSeries σ K
  | 0 => 1
  | j + 1 => logCoordIterCoeff D b j * b + D (logCoordIterCoeff D b j)

omit [CharZero k] in
theorem derivation_iterate_logCoordinate (w : σ) (b : MvPowerSeries σ K) (hb : D (X w) = b * X w) :
    ∀ j, (⇑D)^[j] (X w) = logCoordIterCoeff D b j * X w := by
  intro j
  induction j with
  | zero => simp [logCoordIterCoeff]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, hb, smul_eq_mul, smul_eq_mul, logCoordIterCoeff]; ring

theorem expFlow_logCoordinate (hD : D (X v) = 1) (w : σ) (b : MvPowerSeries σ K) (hb : D (X w) = b * X w) :
    ∃ e : MvPowerSeries σ K, IsUnit e ∧ e - 1 ∈ Ideal.span {(X v : MvPowerSeries σ K)} ∧
      expFlow D v (X w) = e * X w := by
  let c := logCoordIterCoeff D b
  let a : ℕ → MvPowerSeries σ K := fun j => C ((Nat.factorial j : K)⁻¹) * ((-X v) ^ j * c j)
  have ha : ∀ j, a j ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem (X_mem_varsIdeal v)) j))
  have hphi : expFlow D v (X w) = X w * adicSeriesSum a := by
    rw [expFlow_eq_adicSeriesSum, ← adicSeriesSum_mul_left _ _ ha]
    congr 1; funext j
    unfold expFlowTerm
    rw [derivation_iterate_logCoordinate w b hb j]; ring
  let a' : ℕ → MvPowerSeries σ K := fun j => C ((Nat.factorial (j + 1) : K)⁻¹) * (-((-X v) ^ j) * c (j + 1))
  have ha' : ∀ j, a' j ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (neg_mem (Ideal.pow_mem_pow (neg_mem (X_mem_varsIdeal v)) j)))
  have hs : adicSeriesSum a = 1 + X v * adicSeriesSum a' := by
    rw [adicSeriesSum_eq_add_shift a ha, ← adicSeriesSum_mul_left _ _ ha']
    congr 1
    · simp [a, c, logCoordIterCoeff]
    · congr 1; funext j; simp only [a, a']; rw [pow_succ]; ring
  refine ⟨adicSeriesSum a, ?_, ?_, ?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, hs]
    simp
  · rw [hs, add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [hphi, mul_comm]

omit [CharZero k] in
theorem mvPolynomial_coe_eq_aeval_X (p : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => (X i : MvPowerSeries σ K)) p = (p : MvPowerSeries σ K) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.coe_C, mvPowerSeries_algebraMap_eq_C]
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coe_add]
  | mul_X p i hp => rw [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]

theorem varsIdeal_eq_maximalIdeal : varsIdeal σ K = IsLocalRing.maximalIdeal (MvPowerSeries σ K) :=
  (PowerSeries.maximalIdeal_eq_span_X).symm

theorem expFlow_truncTotal_dense (hD : D (X v) = 1) (f : MvPowerSeries σ K) (hf : D f = 0) (N : ℕ) :
    expFlow D v ((truncTotal N f : MvPolynomial σ K) : MvPowerSeries σ K) - f ∈ varsIdeal σ K ^ N := by
  have h1 := PowerSeries.sub_truncTotal_mem_pow N f
  rw [← varsIdeal_eq_maximalIdeal] at h1
  have h2 := expFlow_mem_varsIdeal_pow (D := D) (v := v) _ N h1
  rw [← expFlowHom_apply hD, map_sub, expFlowHom_apply hD, expFlowHom_apply hD, expFlow_of_derivation_eq_zero hD hf] at h2
  have := neg_mem h2
  rwa [neg_sub] at this

end Foliation.CodimOne.Local
