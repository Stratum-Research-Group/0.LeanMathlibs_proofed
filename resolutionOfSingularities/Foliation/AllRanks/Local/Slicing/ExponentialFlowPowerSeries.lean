import Foliation.CodimOne.Local.DerivationExponentialFlowTaylor

universe u v w

open MvPowerSeries Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Phi

variable {k : Type u} [Field k] [CharZero k] {K : Type v} [Field K] [Algebra k K] {σ : Type w} [Fintype σ]

noncomputable def exponentialFlow (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (u : MvPowerSeries σ K)
    (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun m => ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1),
    ((Nat.factorial j : K))⁻¹ * coeff m ((-u) ^ j * (⇑D)^[j] f)

variable (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (u : MvPowerSeries σ K)

noncomputable def exponentialFlowTerm (j : ℕ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  C ((Nat.factorial j : K)⁻¹) * ((-u) ^ j * (⇑D)^[j] f)

variable {u}

omit [CharZero k] in
theorem exponentialFlowTerm_mem_pow (hu : u ∈ varsIdeal σ K) (j : ℕ) (f : MvPowerSeries σ K) : exponentialFlowTerm D u j f ∈ varsIdeal σ K ^ j := by
  unfold exponentialFlowTerm
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ j))
  exact neg_mem hu

omit [CharZero k] in
theorem exponentialFlow_eq_adicSeriesSum (f : MvPowerSeries σ K) : exponentialFlow D u f = adicSeriesSum (fun j => exponentialFlowTerm D u j f) := by
  funext m
  show _ = ∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1), coeff m (exponentialFlowTerm D u j f)
  unfold exponentialFlow
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold exponentialFlowTerm
  rw [coeff_C_mul]

omit [CharZero k] in
theorem exponentialFlow_sub_partialSum_mem_pow (hu : u ∈ varsIdeal σ K) (f : MvPowerSeries σ K) (N : ℕ) :
    exponentialFlow D u f - ∑ j ∈ Finset.range N, exponentialFlowTerm D u j f ∈ varsIdeal σ K ^ N := by
  rw [exponentialFlow_eq_adicSeriesSum]; exact adicSeriesSum_sub_partialSum_mem _ (fun j => exponentialFlowTerm_mem_pow D hu j f) N

variable {D}

theorem derivation_partialSum_exponentialFlowTerm (hD : D u = 1) (f : MvPowerSeries σ K) (N : ℕ) :
    D (∑ j ∈ Finset.range (N + 1), exponentialFlowTerm D u j f) = C ((Nat.factorial N : K)⁻¹) * ((-u) ^ N * (⇑D)^[N + 1] f) := by
  induction N with
  | zero =>
    simp [exponentialFlowTerm]
  | succ N ih =>
    rw [Finset.sum_range_succ, map_add, ih]
    unfold exponentialFlowTerm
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
    linear_combination (-((-u) ^ N * (⇑D)^[N + 1] f)) * hC

theorem derivation_exponentialFlow_eq_zero (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) : D (exponentialFlow D u f) = 0 := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  rw [sub_zero]
  have h1 := CodimOne.PowerSeries.derivationMapsPowSuccToPow k _ D _ N _ (exponentialFlow_sub_partialSum_mem_pow D hu f (N + 1))
  rw [map_sub, derivation_partialSum_exponentialFlowTerm hD] at h1
  have h2 : C ((Nat.factorial N : K)⁻¹) * ((-u) ^ N * (⇑D)^[N + 1] f) ∈ varsIdeal σ K ^ N :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hu) N))
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

variable (D u) in

noncomputable def exponentialFlowDifferenceQuotient (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  adicSeriesSum (fun j => C ((Nat.factorial (j + 1) : K)⁻¹) * (-((-u) ^ j) * (⇑D)^[j + 1] f))

omit [CharZero k] in
theorem exponentialFlow_eq_add_mul_differenceQuotient (hu : u ∈ varsIdeal σ K) (f : MvPowerSeries σ K) : exponentialFlow D u f = f + u * exponentialFlowDifferenceQuotient D u f := by
  rw [exponentialFlow_eq_adicSeriesSum]
  rw [adicSeriesSum_eq_add_shift (fun j => exponentialFlowTerm D u j f) (fun j => exponentialFlowTerm_mem_pow D hu j f)]
  have h0 : exponentialFlowTerm D u 0 f = f := by simp [exponentialFlowTerm]
  rw [h0, exponentialFlowDifferenceQuotient, ← adicSeriesSum_mul_left]
  · congr 1
    congr 1; funext j
    unfold exponentialFlowTerm
    rw [pow_succ]; ring
  · intro j
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (neg_mem (Ideal.pow_mem_pow (neg_mem hu) j)))

omit [CharZero k] in
theorem exponentialFlow_sub_self_mem_span (hu : u ∈ varsIdeal σ K) (f : MvPowerSeries σ K) : exponentialFlow D u f - f ∈ Ideal.span {u} := by
  rw [exponentialFlow_eq_add_mul_differenceQuotient hu, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

omit [CharZero k] in
theorem ne_zero_of_derivation_eq_one (hD : D u = 1) : u ≠ 0 := by
  intro h
  rw [h, map_zero] at hD
  have := congrArg (coeff (0 : σ →₀ ℕ)) hD
  simp at this

theorem exists_pow_succ_mul_of_derivation_eq_zero (hD : D u = 1) {g h : MvPowerSeries σ K} (n : ℕ) (hg : g = u ^ (n + 1) * h) (hDg : D g = 0) :
    ∃ h', g = u ^ (n + 2) * h' := by
  rw [hg, D.leibniz, D.leibniz_pow, hD] at hDg
  simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one, Nat.add_sub_cancel] at hDg
  have hfac : u ^ n * (u * D h + ((n + 1 : ℕ) : MvPowerSeries σ K) * h) = 0 := by
    rw [← hDg]; push_cast; ring
  have hne : u ^ n ≠ 0 := pow_ne_zero _ (ne_zero_of_derivation_eq_one hD)
  have h2 := (mul_eq_zero.mp hfac).resolve_left hne
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨C (-((n + 1 : ℕ) : K)⁻¹) * D h, ?_⟩
  have e2 : (C (((n + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * ((n + 1 : ℕ) : MvPowerSeries σ K) = 1 := by
    rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul, inv_mul_cancel₀ hn, map_one]
  have hh : h = u * (C (-((n + 1 : ℕ) : K)⁻¹) * D h) := by
    rw [map_neg]
    linear_combination (C (((n + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * h2 - h * e2
  rw [hg]; conv_lhs => rw [hh]
  ring

theorem eq_zero_of_derivation_eq_zero_of_mem_span (hu : u ∈ varsIdeal σ K) (hD : D u = 1) {g : MvPowerSeries σ K} (hDg : D g = 0)
    (hg : g ∈ Ideal.span {u}) : g = 0 := by
  obtain ⟨h0, hh0⟩ := Ideal.mem_span_singleton'.mp hg
  have hall : ∀ n : ℕ, ∃ h, g = u ^ (n + 1) * h := by
    intro n
    induction n with
    | zero => exact ⟨h0, by rw [← hh0]; ring⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih
      exact exists_pow_succ_mul_of_derivation_eq_zero hD n hh hDg
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨h, hh⟩ := hall N
  rw [sub_zero, hh]
  exact varsIdeal_pow_antitone (Nat.le_succ N) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))

theorem eq_of_derivation_eq_zero_of_sub_mem_span (hu : u ∈ varsIdeal σ K) (hD : D u = 1) {g₁ g₂ : MvPowerSeries σ K} (h1 : D g₁ = 0) (h2 : D g₂ = 0)
    (h : g₁ - g₂ ∈ Ideal.span {u}) : g₁ = g₂ :=
  sub_eq_zero.mp (eq_zero_of_derivation_eq_zero_of_mem_span hu hD (by rw [map_sub, h1, h2, sub_zero]) h)

theorem exponentialFlow_add (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f g : MvPowerSeries σ K) :
    exponentialFlow D u (f + g) = exponentialFlow D u f + exponentialFlow D u g := by
  apply eq_of_derivation_eq_zero_of_sub_mem_span hu hD (derivation_exponentialFlow_eq_zero hu hD _) (by rw [map_add, derivation_exponentialFlow_eq_zero hu hD, derivation_exponentialFlow_eq_zero hu hD, add_zero])
  have := sub_mem (sub_mem (exponentialFlow_sub_self_mem_span (D := D) hu (f + g)) (exponentialFlow_sub_self_mem_span (D := D) hu f))
    (exponentialFlow_sub_self_mem_span (D := D) hu g)
  convert this using 1; ring

theorem exponentialFlow_mul (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f g : MvPowerSeries σ K) :
    exponentialFlow D u (f * g) = exponentialFlow D u f * exponentialFlow D u g := by
  apply eq_of_derivation_eq_zero_of_sub_mem_span hu hD (derivation_exponentialFlow_eq_zero hu hD _)
    (by rw [D.leibniz, derivation_exponentialFlow_eq_zero hu hD, derivation_exponentialFlow_eq_zero hu hD, smul_zero, smul_zero, add_zero])
  rw [exponentialFlow_eq_add_mul_differenceQuotient hu (f := f * g), exponentialFlow_eq_add_mul_differenceQuotient hu (f := f), exponentialFlow_eq_add_mul_differenceQuotient hu (f := g)]
  have : f * g + u * exponentialFlowDifferenceQuotient D u (f * g) - (f + u * exponentialFlowDifferenceQuotient D u f) * (g + u * exponentialFlowDifferenceQuotient D u g) =
      u * (exponentialFlowDifferenceQuotient D u (f * g) - f * exponentialFlowDifferenceQuotient D u g - exponentialFlowDifferenceQuotient D u f * g - u * exponentialFlowDifferenceQuotient D u f * exponentialFlowDifferenceQuotient D u g) := by ring
  rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem exponentialFlow_of_derivation_eq_zero (hu : u ∈ varsIdeal σ K) (hD : D u = 1) {f : MvPowerSeries σ K} (hf : D f = 0) : exponentialFlow D u f = f :=
  eq_of_derivation_eq_zero_of_sub_mem_span hu hD (derivation_exponentialFlow_eq_zero hu hD _) hf (exponentialFlow_sub_self_mem_span hu f)

theorem exponentialFlow_one (hu : u ∈ varsIdeal σ K) (hD : D u = 1) : exponentialFlow D u 1 = 1 := exponentialFlow_of_derivation_eq_zero hu hD D.map_one_eq_zero

theorem exponentialFlow_self (hu : u ∈ varsIdeal σ K) (hD : D u = 1) : exponentialFlow D u u = 0 :=
  eq_zero_of_derivation_eq_zero_of_mem_span hu hD (derivation_exponentialFlow_eq_zero hu hD _) (by
    have := add_mem (exponentialFlow_sub_self_mem_span (D := D) hu u) (Ideal.mem_span_singleton_self u)
    rwa [sub_add_cancel] at this)

theorem exponentialFlow_eq_zero_iff (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) :
    exponentialFlow D u f = 0 ↔ f ∈ Ideal.span {u} := by
  constructor
  · intro h
    have := neg_mem (exponentialFlow_sub_self_mem_span (D := D) hu f)
    rwa [h, zero_sub, neg_neg] at this
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [exponentialFlow_mul hu hD, exponentialFlow_self hu hD, MulZeroClass.mul_zero]

omit [CharZero k] in
theorem exponentialFlow_mem_pow (hu : u ∈ varsIdeal σ K) (f : MvPowerSeries σ K) (N : ℕ) (hf : f ∈ varsIdeal σ K ^ N) :
    exponentialFlow D u f ∈ varsIdeal σ K ^ N := by
  have h1 := exponentialFlow_sub_partialSum_mem_pow D hu f N
  have h2 : ∑ j ∈ Finset.range N, exponentialFlowTerm D u j f ∈ varsIdeal σ K ^ N := by
    refine Ideal.sum_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold exponentialFlowTerm
    refine Ideal.mul_mem_left _ _ ?_
    have hle : varsIdeal σ K ^ j * varsIdeal σ K ^ (N - j) ≤ varsIdeal σ K ^ N := by
      rw [← pow_add, Nat.add_sub_cancel' hj.le]
    exact hle (Ideal.mul_mem_mul (Ideal.pow_mem_pow (neg_mem hu) j) (derivation_iterate_mem_varsIdeal_pow D f N hf j hj.le))
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this

noncomputable def exponentialFlowRingHom (hu : u ∈ varsIdeal σ K) (hD : D u = 1) : MvPowerSeries σ K →+* MvPowerSeries σ K where
  toFun := exponentialFlow D u
  map_one' := exponentialFlow_one hu hD
  map_mul' := exponentialFlow_mul hu hD
  map_zero' := by
    have := exponentialFlow_add hu hD (0 : MvPowerSeries σ K) 0
    rw [add_zero] at this
    linear_combination -this
  map_add' := exponentialFlow_add hu hD

theorem exponentialFlowRingHom_apply (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) :
    exponentialFlowRingHom hu hD f = exponentialFlow D u f := rfl

omit [CharZero k] in
theorem mem_span_singleton_pow_iff_exists_mul (N : ℕ) (g : MvPowerSeries σ K) : g ∈ Ideal.span {u} ^ N ↔ ∃ a, g = u ^ N * a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, mul_comm _ _⟩

theorem mem_span_pow_succ_of_derivation_mem_span_pow (hD : D u = 1) : ∀ (N : ℕ) (g : MvPowerSeries σ K),
    g ∈ Ideal.span {u} → D g ∈ Ideal.span {u} ^ N → g ∈ Ideal.span {u} ^ (N + 1) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  intro N
  induction N with
  | zero => intro g hg _; simpa using hg
  | succ N ih =>
    intro g hg hDg
    have hDg' : D g ∈ Ideal.span {u} ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) hDg
    obtain ⟨h, hh⟩ := (mem_span_singleton_pow_iff_exists_mul _ _).mp (ih g hg hDg')
    obtain ⟨a, ha⟩ := (mem_span_singleton_pow_iff_exists_mul _ _).mp hDg
    rw [hh, D.leibniz, D.leibniz_pow, hD] at ha
    simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one, Nat.add_sub_cancel] at ha
    have hfac : u ^ N * (((N + 1 : ℕ) : MvPowerSeries σ K) * h - u * (a - D h)) = 0 := by
      linear_combination ha
    have hne : u ^ N ≠ 0 := pow_ne_zero _ (ne_zero_of_derivation_eq_one hD)
    have h2 := (mul_eq_zero.mp hfac).resolve_left hne
    have hn : ((N + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have e2 : (C (((N + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * ((N + 1 : ℕ) : MvPowerSeries σ K) = 1 := by
      rw [← map_natCast (C (σ := σ) (R := K)), ← map_mul, inv_mul_cancel₀ hn, map_one]
    have hh2 : h = u * (C (((N + 1 : ℕ) : K)⁻¹) * (a - D h)) := by
      linear_combination (C (((N + 1 : ℕ) : K)⁻¹) : MvPowerSeries σ K) * h2 - h * e2
    rw [mem_span_singleton_pow_iff_exists_mul]
    refine ⟨C (((N + 1 : ℕ) : K)⁻¹) * (a - D h), ?_⟩
    rw [hh]; conv_lhs => rw [hh2]
    ring

noncomputable def exponentialFlowTaylorTerm (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (u : MvPowerSeries σ K) (j : ℕ)
    (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  C ((Nat.factorial j : K))⁻¹ * exponentialFlow D u ((⇑D)^[j] f) * u ^ j

theorem derivation_exponentialFlowTaylorTerm_zero (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) : D (exponentialFlowTaylorTerm D u 0 f) = 0 := by
  unfold exponentialFlowTaylorTerm
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, _root_.one_mul, pow_zero, _root_.mul_one,
    Function.iterate_zero, id_eq]
  exact derivation_exponentialFlow_eq_zero hu hD f

theorem derivation_exponentialFlowTaylorTerm_succ (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (j : ℕ) (f : MvPowerSeries σ K) :
    D (exponentialFlowTaylorTerm D u (j + 1) f) = exponentialFlowTaylorTerm D u j (D f) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  unfold exponentialFlowTaylorTerm
  rw [D.leibniz, derivation_C_inv_factorial_mul, derivation_exponentialFlow_eq_zero hu hD, MulZeroClass.mul_zero, smul_zero, add_zero,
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
  linear_combination (exponentialFlow D u ((⇑D)^[j] (D f)) * u ^ j) * hC

theorem derivation_sum_exponentialFlowTaylorTerm (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) (N : ℕ) :
    D (∑ j ∈ Finset.range (N + 1), exponentialFlowTaylorTerm D u j f) = ∑ j ∈ Finset.range N, exponentialFlowTaylorTerm D u j (D f) := by
  rw [map_sum, Finset.sum_range_succ', derivation_exponentialFlowTaylorTerm_zero hu hD, add_zero]
  exact Finset.sum_congr rfl fun j _ => derivation_exponentialFlowTaylorTerm_succ hu hD j f

theorem exponentialFlow_exponentialFlowTaylorTerm_succ (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (j : ℕ) (f : MvPowerSeries σ K) :
    exponentialFlow D u (exponentialFlowTaylorTerm D u (j + 1) f) = 0 := by
  unfold exponentialFlowTaylorTerm
  rw [← exponentialFlowRingHom_apply hu hD, map_mul, map_pow, show exponentialFlowRingHom hu hD u = 0 from exponentialFlow_self hu hD,
    zero_pow (Nat.succ_ne_zero j), MulZeroClass.mul_zero]

theorem exponentialFlow_exponentialFlowTaylorTerm_zero (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) :
    exponentialFlow D u (exponentialFlowTaylorTerm D u 0 f) = exponentialFlow D u f := by
  unfold exponentialFlowTaylorTerm
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, _root_.one_mul, pow_zero, _root_.mul_one,
    Function.iterate_zero, id_eq]
  exact exponentialFlow_of_derivation_eq_zero hu hD (derivation_exponentialFlow_eq_zero hu hD f)

theorem sub_sum_exponentialFlowTaylorTerm_mem_span_pow (hu : u ∈ varsIdeal σ K) (hD : D u = 1) : ∀ (N : ℕ) (f : MvPowerSeries σ K),
    f - ∑ j ∈ Finset.range N, exponentialFlowTaylorTerm D u j f ∈ Ideal.span {u} ^ N := by
  intro N
  induction N with
  | zero => intro f; simp
  | succ N ih =>
    intro f
    apply mem_span_pow_succ_of_derivation_mem_span_pow hD
    · rw [← exponentialFlow_eq_zero_iff hu hD, ← exponentialFlowRingHom_apply hu hD, map_sub, map_sum, exponentialFlowRingHom_apply hu hD,
        Finset.sum_range_succ', exponentialFlowRingHom_apply hu hD]
      simp only [exponentialFlowRingHom_apply hu hD, exponentialFlow_exponentialFlowTaylorTerm_succ hu hD, Finset.sum_const_zero, zero_add, exponentialFlow_exponentialFlowTaylorTerm_zero hu hD,
        sub_self]
    · rw [map_sub, derivation_sum_exponentialFlowTaylorTerm hu hD]
      exact ih (D f)

theorem eq_zero_of_sum_mul_pow_mem_span_pow (hu : u ∈ varsIdeal σ K) (hD : D u = 1) : ∀ (j : ℕ) (a : ℕ → MvPowerSeries σ K),
    (∀ i, D (a i) = 0) → (∀ N : ℕ, ∑ i ∈ Finset.range N, a i * u ^ i ∈ Ideal.span {u} ^ N) → a j = 0 := by
  have h0 : ∀ (a : ℕ → MvPowerSeries σ K), (∀ i, D (a i) = 0) →
      (∀ N : ℕ, ∑ i ∈ Finset.range N, a i * u ^ i ∈ Ideal.span {u} ^ N) → a 0 = 0 := by
    intro a hker hsum
    have := hsum 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, _root_.mul_one, pow_one] at this
    exact eq_zero_of_derivation_eq_zero_of_mem_span hu hD (hker 0) this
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
    obtain ⟨b, hb⟩ := (mem_span_singleton_pow_iff_exists_mul _ _).mp hN
    rw [mem_span_singleton_pow_iff_exists_mul]
    refine ⟨b, ?_⟩
    have hne : u ≠ 0 := ne_zero_of_derivation_eq_one hD
    apply mul_left_cancel₀ hne
    rw [Finset.mul_sum]
    have e : ∑ i ∈ Finset.range N, u * (a (i + 1) * u ^ i) = ∑ i ∈ Finset.range N, a (i + 1) * u ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e, hb]; ring

theorem exists_unit_exponentialFlow_X_of_logCoordinate (hu : u ∈ varsIdeal σ K) (w : σ) (b : MvPowerSeries σ K) (hb : D (X w) = b * X w) :
    ∃ e : MvPowerSeries σ K, IsUnit e ∧ e - 1 ∈ Ideal.span {u} ∧ exponentialFlow D u (X w) = e * X w := by
  let c := logCoordIterCoeff D b
  let a : ℕ → MvPowerSeries σ K := fun j => C ((Nat.factorial j : K)⁻¹) * ((-u) ^ j * c j)
  have ha : ∀ j, a j ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hu) j))
  have hphi : exponentialFlow D u (X w) = X w * adicSeriesSum a := by
    rw [exponentialFlow_eq_adicSeriesSum, ← adicSeriesSum_mul_left _ _ ha]
    congr 1; funext j
    unfold exponentialFlowTerm
    rw [derivation_iterate_logCoordinate w b hb j]; ring
  let a' : ℕ → MvPowerSeries σ K := fun j => C ((Nat.factorial (j + 1) : K)⁻¹) * (-((-u) ^ j) * c (j + 1))
  have ha' : ∀ j, a' j ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (neg_mem (Ideal.pow_mem_pow (neg_mem hu) j)))
  have hs : adicSeriesSum a = 1 + u * adicSeriesSum a' := by
    rw [adicSeriesSum_eq_add_shift a ha, ← adicSeriesSum_mul_left _ _ ha']
    congr 1
    · simp [a, c, logCoordIterCoeff]
    · congr 1; funext j; simp only [a, a']; rw [pow_succ]; ring
  refine ⟨adicSeriesSum a, ?_, ?_, ?_⟩
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, hs]
    have h0 : constantCoeff u = 0 := by
      have := (mem_varsIdeal_pow_iff 1 u).mp (by simpa using hu) 0 (by simp)
      simpa using this
    simp [h0]
  · rw [hs, add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [hphi, mul_comm]

omit [CharZero k] in

theorem adicSeriesSum_eq_sum_range_add_adicSeriesSum (a : ℕ → MvPowerSeries σ K) (ha : ∀ j, a j ∈ varsIdeal σ K ^ j) :
    ∀ M : ℕ, adicSeriesSum a = ∑ j ∈ Finset.range M, a j + adicSeriesSum (fun j => a (j + M)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    have haM : ∀ j, a (j + M) ∈ varsIdeal σ K ^ j := fun j => varsIdeal_pow_antitone (Nat.le_add_right j M) (ha (j + M))
    rw [ih, adicSeriesSum_eq_add_shift _ haM, Finset.sum_range_succ]
    simp only [zero_add]
    have e : (fun j => a (j + 1 + M)) = (fun j => a (j + (M + 1))) := by funext j; congr 1; omega
    rw [e]; ring

omit [CharZero k] in

theorem exponentialFlow_sub_partialSum_mem_span_pow (hu : u ∈ varsIdeal σ K) (f : MvPowerSeries σ K) (M : ℕ) :
    exponentialFlow D u f - ∑ j ∈ Finset.range M, exponentialFlowTerm D u j f ∈ Ideal.span {u} ^ M := by
  rw [exponentialFlow_eq_adicSeriesSum, adicSeriesSum_eq_sum_range_add_adicSeriesSum _ (fun j => exponentialFlowTerm_mem_pow D hu j f) M, add_sub_cancel_left]
  let b : ℕ → MvPowerSeries σ K := fun j => C ((Nat.factorial (j + M) : K)⁻¹) * ((-1) ^ M * ((-u) ^ j *
    (⇑D)^[j + M] f))
  have hb : ∀ j, b j ∈ varsIdeal σ K ^ j := fun j =>
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (neg_mem hu) j)))
  have e : (fun j => exponentialFlowTerm D u (j + M) f) = fun j => u ^ M * b j := by
    funext j; unfold exponentialFlowTerm; simp only [b]; rw [pow_add, neg_pow u M]; ring
  rw [e, adicSeriesSum_mul_left _ _ hb, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem exponentialFlow_truncTotal_sub_mem_pow (hu : u ∈ varsIdeal σ K) (hD : D u = 1) (f : MvPowerSeries σ K) (hf : D f = 0) (N : ℕ) :
    exponentialFlow D u ((truncTotal N f : MvPolynomial σ K) : MvPowerSeries σ K) - f ∈ varsIdeal σ K ^ N := by
  have h1 := CodimOne.PowerSeries.sub_truncTotal_mem_pow N f
  rw [← varsIdeal_eq_maximalIdeal] at h1
  have h2 := exponentialFlow_mem_pow (D := D) hu _ N h1
  rw [← exponentialFlowRingHom_apply hu hD, map_sub, exponentialFlowRingHom_apply hu hD, exponentialFlowRingHom_apply hu hD, exponentialFlow_of_derivation_eq_zero hu hD hf] at h2
  have := neg_mem h2
  rwa [neg_sub] at this

end Phi

end Foliation.AllRanks.Local.Slicing
