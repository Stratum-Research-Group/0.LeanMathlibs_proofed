import Mathlib
import Foliation.CodimOne.PowerSeries.OrderFiltration
import Foliation.CodimOne.PowerSeries.RegularityAndDerivations

universe u v w

open MvPowerSeries

namespace Foliation.CodimOne.Local

section Ideal

variable {K : Type v} [Field K] {σ : Type w} [Fintype σ]

noncomputable def varsIdeal (σ : Type w) (K : Type v) [Field K] : Ideal (MvPowerSeries σ K) :=
  Ideal.span (Set.range (X : σ → MvPowerSeries σ K))

theorem one_le_order_of_mem_varsIdeal {f : MvPowerSeries σ K} (hf : f ∈ varsIdeal σ K) : 1 ≤ f.order := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, rfl⟩
    exact (one_le_order_iff_constCoeff_eq_zero).mpr (by simp)
  · simp
  · intro x y _ _ hx hy; exact le_trans (le_min hx hy) min_order_le_add
  · intro a x _ hx; rw [smul_eq_mul]; exact le_trans (le_trans hx le_add_self) le_order_mul

theorem le_order_of_mem_varsIdeal_pow : ∀ (N : ℕ) (f : MvPowerSeries σ K), f ∈ varsIdeal σ K ^ N → (N : ℕ∞) ≤ f.order := by
  intro N
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      calc ((N + 1 : ℕ) : ℕ∞) = 1 + (N : ℕ∞) := by push_cast; ring
        _ ≤ a.order + b.order := add_le_add (one_le_order_of_mem_varsIdeal ha) (ih b hb)
        _ ≤ (a * b).order := le_order_mul
    · intro x y hx hy; exact le_trans (le_min hx hy) min_order_le_add

theorem mem_varsIdeal_pow_iff (N : ℕ) (f : MvPowerSeries σ K) :
    f ∈ varsIdeal σ K ^ N ↔ ∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0 := by
  constructor
  · intro hf n hn
    apply coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast hn) (le_order_of_mem_varsIdeal_pow N f hf)
  · exact PowerSeries.mem_pow_span_X_of_coeff_eq_zero N f

theorem eq_of_forall_sub_mem_varsIdeal_pow {f g : MvPowerSeries σ K} (h : ∀ N : ℕ, f - g ∈ varsIdeal σ K ^ N) : f = g := by
  ext n
  have := (mem_varsIdeal_pow_iff (n.degree + 1) (f - g)).mp (h _) n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem varsIdeal_pow_antitone {M N : ℕ} (h : M ≤ N) : varsIdeal σ K ^ N ≤ varsIdeal σ K ^ M := Ideal.pow_le_pow_right h

theorem X_mem_varsIdeal (i : σ) : (X i : MvPowerSeries σ K) ∈ varsIdeal σ K := Ideal.subset_span ⟨i, rfl⟩

noncomputable def adicSeriesSum (a : ℕ → MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun n => ∑ j ∈ Finset.range (n.sum (fun _ e => e) + 1), coeff n (a j)

theorem finsupp_sum_id_eq_degree (n : σ →₀ ℕ) : (n.sum fun _ e => e) = n.degree := by
  rw [Finsupp.degree_apply, Finsupp.sum]

theorem coeff_adicSeriesSum (a : ℕ → MvPowerSeries σ K) (n : σ →₀ ℕ) :
    coeff n (adicSeriesSum a) = ∑ j ∈ Finset.range (n.degree + 1), coeff n (a j) := by
  rw [← finsupp_sum_id_eq_degree]; rfl

theorem adicSeriesSum_sub_partialSum_mem (a : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) (N : ℕ) :
    adicSeriesSum a - ∑ j ∈ Finset.range N, a j ∈ varsIdeal σ K ^ N := by
  rw [mem_varsIdeal_pow_iff]
  intro n hn
  rw [map_sub, coeff_adicSeriesSum, map_sum, sub_eq_zero]
  have hz : ∀ j, n.degree < j → coeff n (a j) = 0 := fun j hj => (mem_varsIdeal_pow_iff j (a j)).mp (ha j) n hj
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j hj hj'
    rw [Finset.mem_range] at hj'
    exact hz j (by omega)

theorem adicSeriesSum_mul_left (g : MvPowerSeries σ K) (a : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) :
    adicSeriesSum (fun j => g * a j) = g * adicSeriesSum a := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have h1 := adicSeriesSum_sub_partialSum_mem (fun j => g * a j) (fun j => Ideal.mul_mem_left _ g (ha j)) N
  have h2 := Ideal.mul_mem_left (varsIdeal σ K ^ N) g (adicSeriesSum_sub_partialSum_mem a ha N)
  have e : adicSeriesSum (fun j => g * a j) - g * adicSeriesSum a =
      (adicSeriesSum (fun j => g * a j) - ∑ j ∈ Finset.range N, g * a j) - g * (adicSeriesSum a - ∑ j ∈ Finset.range N, a j) := by
    rw [mul_sub, Finset.mul_sum]; ring
  rw [e]; exact sub_mem h1 h2

theorem adicSeriesSum_eq_add_shift (a : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) :
    adicSeriesSum a = a 0 + adicSeriesSum (fun j => a (j + 1)) := by
  have ha' : ∀ j, a (j + 1) ∈ varsIdeal σ K ^ j := fun j => varsIdeal_pow_antitone (Nat.le_succ j) (ha (j + 1))
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  have h1 := varsIdeal_pow_antitone (Nat.le_succ N) (adicSeriesSum_sub_partialSum_mem a ha (N + 1))
  have h2 := adicSeriesSum_sub_partialSum_mem (fun j => a (j + 1)) ha' N
  have e : adicSeriesSum a - (a 0 + adicSeriesSum (fun j => a (j + 1))) =
      (adicSeriesSum a - ∑ j ∈ Finset.range (N + 1), a j) - (adicSeriesSum (fun j => a (j + 1)) - ∑ j ∈ Finset.range N, a (j + 1)) := by
    rw [Finset.sum_range_succ']; ring
  rw [e]; exact sub_mem h1 h2

end Ideal

section Phi

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [Fintype σ]

noncomputable def expFlow (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (v : σ)
    (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun m => ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1),
    ((Nat.factorial j : K))⁻¹ * coeff m ((-X v) ^ j * (⇑D)^[j] f)

variable (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (v : σ)

noncomputable def expFlowTerm (j : ℕ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  C ((Nat.factorial j : K)⁻¹) * ((-X v) ^ j * (⇑D)^[j] f)

omit [CharZero k] in
theorem expFlowTerm_mem_varsIdeal_pow (j : ℕ) (f : MvPowerSeries σ K) : expFlowTerm D v j f ∈ varsIdeal σ K ^ j := by
  unfold expFlowTerm
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ j))
  exact neg_mem (X_mem_varsIdeal v)

omit [CharZero k] in
theorem expFlow_eq_adicSeriesSum (f : MvPowerSeries σ K) : expFlow D v f = adicSeriesSum (fun j => expFlowTerm D v j f) := by
  funext m
  show _ = ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1), coeff m (expFlowTerm D v j f)
  unfold expFlow
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold expFlowTerm
  rw [coeff_C_mul]

omit [CharZero k] in
theorem expFlow_sub_partialSum_mem (f : MvPowerSeries σ K) (N : ℕ) :
    expFlow D v f - ∑ j ∈ Finset.range N, expFlowTerm D v j f ∈ varsIdeal σ K ^ N := by
  rw [expFlow_eq_adicSeriesSum]; exact adicSeriesSum_sub_partialSum_mem _ (fun j => expFlowTerm_mem_varsIdeal_pow D v j f) N

omit [CharZero k] in

theorem derivation_C_algebraMap_eq_zero (c : k) : D (C (algebraMap k K c)) = 0 := by
  have : (C (algebraMap k K c) : MvPowerSeries σ K) = algebraMap k (MvPowerSeries σ K) c := by
    rw [MvPowerSeries.algebraMap_apply]
  rw [this, D.map_algebraMap]

omit [CharZero k] in
theorem derivation_C_algebraMap_mul (c : k) (g : MvPowerSeries σ K) :
    D (C (algebraMap k K c) * g) = C (algebraMap k K c) * D g := by
  rw [D.leibniz, derivation_C_algebraMap_eq_zero, smul_zero, add_zero, smul_eq_mul]

theorem inv_factorial_eq_algebraMap (j : ℕ) : ((Nat.factorial j : K))⁻¹ = algebraMap k K ((Nat.factorial j : k)⁻¹) := by
  rw [map_inv₀, map_natCast]

theorem derivation_C_inv_factorial_mul (j : ℕ) (g : MvPowerSeries σ K) :
    D (C ((Nat.factorial j : K)⁻¹) * g) = C ((Nat.factorial j : K)⁻¹) * D g := by
  rw [inv_factorial_eq_algebraMap (k := k)]; exact derivation_C_algebraMap_mul D _ g

omit [CharZero k] in
theorem derivation_iterate_mem_varsIdeal_pow (f : MvPowerSeries σ K) (N : ℕ) (hf : f ∈ varsIdeal σ K ^ N) :
    ∀ j ≤ N, (⇑D)^[j] f ∈ varsIdeal σ K ^ (N - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using hf
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    have h1 := ih (by omega)
    have e : N - j = (N - (j + 1)) + 1 := by omega
    rw [e] at h1
    exact PowerSeries.derivationMapsPowSuccToPow k _ D _ _ _ h1

variable {D v}

theorem derivation_expFlow_partialSum (hD : D (X v) = 1) (f : MvPowerSeries σ K) (N : ℕ) :
    D (∑ j ∈ Finset.range (N + 1), expFlowTerm D v j f) = C ((Nat.factorial N : K)⁻¹) * ((-X v) ^ N * (⇑D)^[N + 1] f) := by
  induction N with
  | zero =>
    simp [expFlowTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih]
    unfold expFlowTerm
    rw [derivation_C_inv_factorial_mul, D.leibniz, D.leibniz_pow, map_neg, hD]
    rw [Function.iterate_succ_apply' (⇑D) (N + 1) f]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    have hf : ((Nat.factorial (N + 1) : K))⁻¹ * ((N + 1 : ℕ) : K) = ((Nat.factorial N : K))⁻¹ := by
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
      rw [Nat.factorial_succ]; push_cast
      have : (N + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have : (Nat.factorial N : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
      field_simp
    have hC : (C ((Nat.factorial (N + 1) : K)⁻¹) : MvPowerSeries σ K) * ((N + 1 : ℕ) : MvPowerSeries σ K) =
        C ((Nat.factorial N : K)⁻¹) := by
      rw [← hf, map_mul, map_natCast]
    linear_combination (-((-X v) ^ N * (⇑D)^[N + 1] f)) * hC

theorem derivation_expFlow_eq_zero (hD : D (X v) = 1) (f : MvPowerSeries σ K) : D (expFlow D v f) = 0 := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]
  have h1 := PowerSeries.derivationMapsPowSuccToPow k _ D _ N _ (expFlow_sub_partialSum_mem D v f (N + 1))
  rw [map_sub, derivation_expFlow_partialSum hD] at h1
  have h2 : C ((Nat.factorial N : K)⁻¹) * ((-X v) ^ N * (⇑D)^[N + 1] f) ∈ varsIdeal σ K ^ N :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem (X_mem_varsIdeal v)) N))
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

variable (D v) in

noncomputable def expFlowQuotient (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  adicSeriesSum (fun j => C ((Nat.factorial (j + 1) : K)⁻¹) * (-((-X v) ^ j) * (⇑D)^[j + 1] f))

omit [CharZero k] in
theorem expFlow_eq_add_X_mul_expFlowQuotient (f : MvPowerSeries σ K) : expFlow D v f = f + X v * expFlowQuotient D v f := by
  rw [expFlow_eq_adicSeriesSum]
  rw [adicSeriesSum_eq_add_shift (fun j => expFlowTerm D v j f) (fun j => expFlowTerm_mem_varsIdeal_pow D v j f)]
  have h0 : expFlowTerm D v 0 f = f := by simp [expFlowTerm]
  rw [h0, expFlowQuotient, ← adicSeriesSum_mul_left]
  · congr 1
    congr 1; funext j
    unfold expFlowTerm
    rw [pow_succ]; ring
  · intro j
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (neg_mem (Ideal.pow_mem_pow (neg_mem (X_mem_varsIdeal v)) j)))

omit [CharZero k] in
theorem expFlow_sub_mem_span_X (f : MvPowerSeries σ K) : expFlow D v f - f ∈ Ideal.span {(X v : MvPowerSeries σ K)} := by
  rw [expFlow_eq_add_X_mul_expFlowQuotient, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

omit [CharZero k] in
theorem mvPowerSeries_X_ne_zero : (X v : MvPowerSeries σ K) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single v 1)) h
  simp at this

theorem X_pow_succ_dvd_of_derivation_eq_zero (hD : D (X v) = 1) {g h : MvPowerSeries σ K} (n : ℕ) (hg : g = X v ^ (n + 1) * h) (hDg : D g = 0) :
    ∃ h', g = X v ^ (n + 2) * h' := by
  rw [hg, D.leibniz, D.leibniz_pow, hD] at hDg
  simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one, Nat.add_sub_cancel] at hDg
  have hfac : X v ^ n * (X v * D h + ((n + 1 : ℕ) : MvPowerSeries σ K) * h) = 0 := by
    rw [← hDg]; push_cast; ring
  have hne : X v ^ n ≠ 0 := pow_ne_zero _ (mvPowerSeries_X_ne_zero (K := K) (v := v))
  have h2 := (mul_eq_zero.mp hfac).resolve_left hne
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨C (-((n + 1 : ℕ) : K)⁻¹) * D h, ?_⟩
  have e2 : (C (((n + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * ((n + 1 : ℕ) : MvPowerSeries σ K) = 1 := by
    rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hh : h = X v * (C (-((n + 1 : ℕ) : K)⁻¹) * D h) := by
    rw [map_neg]
    linear_combination (C (((n + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * h2 - h * e2
  rw [hg]; conv_lhs => rw [hh]
  ring

theorem eq_zero_of_derivation_eq_zero_of_mem_span_X (hD : D (X v) = 1) {g : MvPowerSeries σ K} (hDg : D g = 0)
    (hg : g ∈ Ideal.span {(X v : MvPowerSeries σ K)}) : g = 0 := by
  obtain ⟨h0, hh0⟩ := Ideal.mem_span_singleton'.mp hg
  have hall : ∀ n : ℕ, ∃ h, g = X v ^ (n + 1) * h := by
    intro n
    induction n with
    | zero => exact ⟨h0, by rw [← hh0]; ring⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih
      exact X_pow_succ_dvd_of_derivation_eq_zero hD n hh hDg
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨h, hh⟩ := hall N
  rw [sub_zero, hh]
  exact varsIdeal_pow_antitone (Nat.le_succ N) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (X_mem_varsIdeal v) _))

theorem eq_of_derivation_eq_zero_of_sub_mem_span_X (hD : D (X v) = 1) {g₁ g₂ : MvPowerSeries σ K} (h1 : D g₁ = 0) (h2 : D g₂ = 0)
    (h : g₁ - g₂ ∈ Ideal.span {(X v : MvPowerSeries σ K)}) : g₁ = g₂ :=
  sub_eq_zero.mp (eq_zero_of_derivation_eq_zero_of_mem_span_X hD (by rw [map_sub, h1, h2, sub_zero]) h)

theorem expFlow_add (hD : D (X v) = 1) (f g : MvPowerSeries σ K) : expFlow D v (f + g) = expFlow D v f + expFlow D v g := by
  apply eq_of_derivation_eq_zero_of_sub_mem_span_X hD (derivation_expFlow_eq_zero hD _) (by rw [map_add, derivation_expFlow_eq_zero hD, derivation_expFlow_eq_zero hD, add_zero])
  have := sub_mem (sub_mem (expFlow_sub_mem_span_X (D := D) (v := v) (f + g)) (expFlow_sub_mem_span_X (D := D) (v := v) f))
    (expFlow_sub_mem_span_X (D := D) (v := v) g)
  convert this using 1; ring

theorem expFlow_mul (hD : D (X v) = 1) (f g : MvPowerSeries σ K) : expFlow D v (f * g) = expFlow D v f * expFlow D v g := by
  apply eq_of_derivation_eq_zero_of_sub_mem_span_X hD (derivation_expFlow_eq_zero hD _) (by rw [D.leibniz, derivation_expFlow_eq_zero hD, derivation_expFlow_eq_zero hD, smul_zero, smul_zero, add_zero])
  rw [expFlow_eq_add_X_mul_expFlowQuotient (f := f * g), expFlow_eq_add_X_mul_expFlowQuotient (f := f), expFlow_eq_add_X_mul_expFlowQuotient (f := g)]
  have : f * g + X v * expFlowQuotient D v (f * g) - (f + X v * expFlowQuotient D v f) * (g + X v * expFlowQuotient D v g) =
      X v * (expFlowQuotient D v (f * g) - f * expFlowQuotient D v g - expFlowQuotient D v f * g - X v * expFlowQuotient D v f * expFlowQuotient D v g) := by ring
  rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem expFlow_of_derivation_eq_zero (hD : D (X v) = 1) {f : MvPowerSeries σ K} (hf : D f = 0) : expFlow D v f = f :=
  eq_of_derivation_eq_zero_of_sub_mem_span_X hD (derivation_expFlow_eq_zero hD _) hf (expFlow_sub_mem_span_X f)

theorem expFlow_one (hD : D (X v) = 1) : expFlow D v 1 = 1 := expFlow_of_derivation_eq_zero hD D.map_one_eq_zero

theorem expFlow_X (hD : D (X v) = 1) : expFlow D v (X v) = 0 :=
  eq_zero_of_derivation_eq_zero_of_mem_span_X hD (derivation_expFlow_eq_zero hD _) (by
    have := add_mem (expFlow_sub_mem_span_X (D := D) (v := v) (X v)) (Ideal.mem_span_singleton_self (X v : MvPowerSeries σ K))
    rwa [sub_add_cancel] at this)

theorem expFlow_eq_zero_iff (hD : D (X v) = 1) (f : MvPowerSeries σ K) :
    expFlow D v f = 0 ↔ f ∈ Ideal.span {(X v : MvPowerSeries σ K)} := by
  constructor
  · intro h
    have := neg_mem (expFlow_sub_mem_span_X (D := D) (v := v) f)
    rwa [h, zero_sub, neg_neg] at this
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [expFlow_mul hD, expFlow_X hD, MulZeroClass.mul_zero]

omit [CharZero k] in
theorem expFlow_mem_varsIdeal_pow (f : MvPowerSeries σ K) (N : ℕ) (hf : f ∈ varsIdeal σ K ^ N) : expFlow D v f ∈ varsIdeal σ K ^ N := by
  have h1 := expFlow_sub_partialSum_mem D v f N
  have h2 : ∑ j ∈ Finset.range N, expFlowTerm D v j f ∈ varsIdeal σ K ^ N := by
    refine Ideal.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold expFlowTerm
    refine Ideal.mul_mem_left _ _ ?_
    have hle : varsIdeal σ K ^ j * varsIdeal σ K ^ (N - j) ≤ varsIdeal σ K ^ N := by
      rw [← pow_add, Nat.add_sub_cancel' hj.le]
    exact hle (Ideal.mul_mem_mul (Ideal.pow_mem_pow (neg_mem (X_mem_varsIdeal v)) j) (derivation_iterate_mem_varsIdeal_pow D f N hf j hj.le))
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

end Phi

end Foliation.CodimOne.Local
