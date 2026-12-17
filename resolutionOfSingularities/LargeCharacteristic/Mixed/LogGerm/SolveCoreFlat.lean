import LargeCharacteristic.Mixed.LogGerm.SolveCoreSteps

noncomputable section

open scoped ENNReal

namespace LargeCharacteristic.Mixed

open MonicSystem

section Grades

variable {σ κ : Type*} [Fintype σ] [Field κ] {M : Type*} [AddCommMonoid M]

private def solveCoreG (δ : σ → M) (D : M) (g : MvPowerSeries σ κ) : Prop :=
  ∀ b : σ →₀ ℕ, MvPowerSeries.coeff b g ≠ 0 → ∑ s, b s • δ s = D

private theorem solveCoreG_iff_hom (e : σ → ℕ) (D : ℕ) (g : MvPowerSeries σ κ) :
    solveCoreG e D g ↔ solveCoreHom e D g := by
  simp [solveCoreG, solveCoreHom, smul_eq_mul]

private theorem solveCoreG_iff_homZ (δ : σ → ℤ) (g : MvPowerSeries σ κ) :
    solveCoreG δ 0 g ↔ solveCoreHomZ δ g := by
  simp [solveCoreG, solveCoreHomZ]

private theorem solveCoreG_zero (δ : σ → M) (D : M) : solveCoreG δ D (0 : MvPowerSeries σ κ) := by
  intro b hb
  simp at hb

private theorem solveCoreG_add {δ : σ → M} {D : M} {f g : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) (hg : solveCoreG δ D g) : solveCoreG δ D (f + g) := by
  intro b hb
  rw [map_add] at hb
  by_cases h : MvPowerSeries.coeff b f = 0
  · rw [h, zero_add] at hb
    exact hg b hb
  · exact hf b h

private theorem solveCoreG_neg {δ : σ → M} {D : M} {f : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) : solveCoreG δ D (-f) := by
  intro b hb
  rw [map_neg, neg_ne_zero] at hb
  exact hf b hb

private theorem solveCoreG_sub {δ : σ → M} {D : M} {f g : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) (hg : solveCoreG δ D g) : solveCoreG δ D (f - g) := by
  rw [sub_eq_add_neg]
  exact solveCoreG_add hf (solveCoreG_neg hg)

private theorem solveCoreG_sum {α : Type*} {δ : σ → M} {D : M} (t : Finset α)
    {f : α → MvPowerSeries σ κ} (hf : ∀ x ∈ t, solveCoreG δ D (f x)) :
    solveCoreG δ D (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using solveCoreG_zero δ D
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact solveCoreG_add (hf x (Finset.mem_insert_self x t))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private theorem solveCoreG_mul {δ : σ → M} {D D' : M} {f g : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) (hg : solveCoreG δ D' g) : solveCoreG δ (D + D') (f * g) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_mul] at hb
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  simp only [Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [hf _ (left_ne_zero_of_mul hne), hg _ (right_ne_zero_of_mul hne)]

private theorem solveCoreG_one (δ : σ → M) : solveCoreG δ 0 (1 : MvPowerSeries σ κ) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_one] at hb
  split_ifs at hb with h
  · simp [h]
  · exact absurd rfl hb

private theorem solveCoreG_C (δ : σ → M) (r : κ) : solveCoreG δ 0 (MvPowerSeries.C r : MvPowerSeries σ κ) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_C] at hb
  split_ifs at hb with h
  · simp [h]
  · exact absurd rfl hb

private theorem solveCoreG_X (δ : σ → M) (s : σ) : solveCoreG δ (δ s) (MvPowerSeries.X s : MvPowerSeries σ κ) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_X] at hb
  split_ifs at hb with h
  · subst h
    rw [Finset.sum_eq_single s]
    · simp
    · intro u _ hu
      simp [Ne.symm hu]
    · simp
  · exact absurd rfl hb

private theorem solveCoreG_pow {δ : σ → M} {D : M} {f : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) (n : ℕ) : solveCoreG δ (n • D) (f ^ n) := by
  induction n with
  | zero => simpa using solveCoreG_one (κ := κ) δ
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact solveCoreG_mul ih hf

private theorem solveCoreG_prod {α : Type*} {δ : σ → M} (t : Finset α) {D : α → M}
    {f : α → MvPowerSeries σ κ} (hf : ∀ x ∈ t, solveCoreG δ (D x) (f x)) :
    solveCoreG δ (∑ x ∈ t, D x) (∏ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using solveCoreG_one (κ := κ) δ
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact solveCoreG_mul (hf x (Finset.mem_insert_self x t))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

private theorem solveCoreG_familyMonomial {δ : σ → M} {D : σ → M} {Y : σ → MvPowerSeries σ κ}
    (hY : ∀ s, solveCoreG δ (D s) (Y s)) (β : σ →₀ ℕ) :
    solveCoreG δ (∑ s, β s • D s) (familyMonomial Y β) :=
  solveCoreG_prod Finset.univ fun s _ => solveCoreG_pow (hY s) (β s)

private theorem solveCoreG_smul {δ : σ → M} {D : M} {f : MvPowerSeries σ κ}
    (hf : solveCoreG δ D f) (r : κ) : solveCoreG δ D (r • f) := by
  intro b hb
  rw [MvPowerSeries.coeff_smul] at hb
  exact hf b (right_ne_zero_of_mul hb)

private theorem solveCoreG_weightedPart (d : σ → ℕ) (D : ℕ) (g : MvPowerSeries σ κ) :
    solveCoreG d D (weightedPart (fun s => (d s : ℝ)) (D : ℝ) g) := by
  intro b hb
  rw [scaling_coeff_weightedPart] at hb
  split_ifs at hb with h
  · simp only [exponentWeight] at h
    simp only [smul_eq_mul]
    exact_mod_cast h
  · exact absurd rfl hb

private theorem solveCoreG_weightedPart_eq {d : σ → ℕ} {D : ℕ} {g : MvPowerSeries σ κ}
    (hg : solveCoreG d D g) : weightedPart (fun s => (d s : ℝ)) (D : ℝ) g = g := by
  ext b
  rw [scaling_coeff_weightedPart]
  split_ifs with h
  · rfl
  · by_contra hne
    apply h
    have := hg b (Ne.symm hne)
    simp only [smul_eq_mul] at this
    simp only [exponentWeight]
    exact_mod_cast this

end Grades

section Restrict

variable {ρ τ κ : Type*} [Fintype ρ] [Fintype τ] [Field κ] {M : Type*} [AddCommMonoid M]

private theorem solveCoreR_sum_embDomain (δ : ρ ⊕ τ → M) (b : ρ →₀ ℕ) :
    ∑ s, (Finsupp.embDomain (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) b) s • δ s =
      ∑ s, b s • δ (Sum.inl s) := by
  classical
  rw [Fintype.sum_sum_type]
  simp

private theorem solveCoreR_hom {δ : ρ ⊕ τ → M} {D : M} {g : MvPowerSeries (ρ ⊕ τ) κ}
    (hg : solveCoreG δ D g) :
    solveCoreG (δ ∘ Sum.inl) D (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) g) := by
  intro b hb
  rw [MvPowerSeries.coeff_killCompl] at hb
  have := hg _ hb
  rw [solveCoreR_sum_embDomain] at this
  exact this

private theorem solveCoreR_weightedPart (d : ρ ⊕ τ → ℕ) (D : ℝ) (g : MvPowerSeries (ρ ⊕ τ) κ) :
    MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)
        (weightedPart (fun s => (d s : ℝ)) D g) =
      weightedPart (fun s => (d (Sum.inl s) : ℝ)) D
        (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) g) := by
  ext b
  rw [MvPowerSeries.coeff_killCompl, scaling_coeff_weightedPart, scaling_coeff_weightedPart,
    MvPowerSeries.coeff_killCompl]
  have h := solveCoreR_sum_embDomain (τ := τ) (fun s => (d s : ℝ)) b
  simp only [nsmul_eq_mul] at h
  simp only [exponentWeight]
  rw [h]

end Restrict

section Ideals

variable {σ κ : Type*} [Fintype σ] [Field κ]

private theorem solveCoreI_pow_mem (C : Centre σ κ) {y : MvPowerSeries σ κ} {u : ℝ}
    (hy : y ∈ C.ideal u) (n : ℕ) : y ^ n ∈ C.ideal (n * u) := by
  induction n with
  | zero =>
    rw [pow_zero, C.ideal_of_nonpos (by simp)]
    exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ]
    have := C.ideal_mul_le (n * u) u (Ideal.mul_mem_mul ih hy)
    convert this using 2
    push_cast
    ring

private theorem solveCoreI_familyMonomial_mem (C : Centre σ κ) {y : σ → MvPowerSeries σ κ}
    {u : σ → ℝ} (hy : ∀ s, y s ∈ C.ideal (u s)) (β : σ →₀ ℕ) :
    familyMonomial y β ∈ C.ideal (∑ s, (β s : ℝ) * u s) := by
  classical
  unfold familyMonomial
  have key : ∀ t : Finset σ, ∏ s ∈ t, y s ^ β s ∈ C.ideal (∑ s ∈ t, (β s : ℝ) * u s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (solveCoreI_pow_mem C (hy x) (β x)) ih)
  exact key Finset.univ

end Ideals

section Taylor

variable {σ κ : Type*} [Fintype σ] [Field κ]

private theorem solveCoreT_hom {d : σ → ℕ} {N deg : ℕ} (f : Polynomial (MvPowerSeries σ κ))
    (hdeg : f.natDegree ≤ deg) (hf : ∀ l ≤ deg, solveCoreG d (l * N) (f.coeff (deg - l)))
    {c : MvPowerSeries σ κ} (hc : solveCoreG d N c) {l : ℕ} (hl : l ≤ deg) :
    solveCoreG d (l * N) ((Polynomial.taylor c f).coeff (deg - l)) := by
  classical
  rw [Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' (n := deg + 1)]
  · refine solveCoreG_sum _ fun i hi => ?_
    rw [Polynomial.hasseDeriv_coeff]
    by_cases hil : i ≤ l
    · have h1 := hf (l - i) (by omega)
      have e1 : deg - (l - i) = i + (deg - l) := by omega
      rw [e1] at h1
      have h2 := solveCoreG_mul (solveCoreG_mul (solveCoreG_C (κ := κ) d
        (((i + (deg - l)).choose (deg - l) : ℕ) : κ)) h1) (solveCoreG_pow hc i)
      have e2 : 0 + (l - i) * N + i • N = l * N := by
        rw [smul_eq_mul, zero_add, ← add_mul, Nat.sub_add_cancel hil]
      rw [e2] at h2
      convert h2 using 2
      rw [map_natCast]
    · have : f.coeff (i + (deg - l)) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, mul_zero, zero_mul]
      exact solveCoreG_zero d _
  · calc (Polynomial.hasseDeriv (deg - l) f).natDegree ≤ f.natDegree - (deg - l) :=
          Polynomial.natDegree_hasseDeriv_le _ _
      _ < deg + 1 := by omega

end Taylor

section Filter

variable {σ κ : Type*} [Fintype σ] [Field κ] {r : ℕ}

private def solveCoreFilt (δ : Fin r → σ → ℤ) (K : Finset (Fin r)) (y : MvPowerSeries σ κ) :
    MvPowerSeries σ κ :=
  fun b => if ∀ k ∈ K, ∑ s, (b s : ℤ) * δ k s = 0 then MvPowerSeries.coeff b y else 0

private theorem solveCoreFilt_coeff (δ : Fin r → σ → ℤ) (K : Finset (Fin r)) (y : MvPowerSeries σ κ)
    (b : σ →₀ ℕ) : MvPowerSeries.coeff b (solveCoreFilt δ K y) =
      if ∀ k ∈ K, ∑ s, (b s : ℤ) * δ k s = 0 then MvPowerSeries.coeff b y else 0 := rfl

private theorem solveCoreFilt_empty (δ : Fin r → σ → ℤ) (y : MvPowerSeries σ κ) :
    solveCoreFilt δ ∅ y = y := by
  ext b
  rw [solveCoreFilt_coeff, if_pos (fun k hk => absurd hk (Finset.notMem_empty k))]

private theorem solveCoreFilt_G {M : Type*} [AddCommMonoid M] {e : σ → M} {D : M}
    (δ : Fin r → σ → ℤ) (K : Finset (Fin r)) {y : MvPowerSeries σ κ} (hy : solveCoreG e D y) :
    solveCoreG e D (solveCoreFilt δ K y) := by
  intro b hb
  rw [solveCoreFilt_coeff] at hb
  split_ifs at hb
  · exact hy b hb
  · exact absurd rfl hb

private theorem solveCoreFilt_zero (δ : Fin r → σ → ℤ) {y : MvPowerSeries σ κ} (k : Fin r) :
    solveCoreG (δ k) 0 (solveCoreFilt δ Finset.univ y) := by
  intro b hb
  rw [solveCoreFilt_coeff] at hb
  split_ifs at hb with h
  · have := h k (Finset.mem_univ k)
    simpa [nsmul_eq_mul] using this
  · exact absurd rfl hb

private theorem solveCoreFilt_insert (δ : Fin r → σ → ℤ) {d d' : σ → ℕ} {M D : ℕ} {k : Fin r}
    (hd' : ∀ s, (d' s : ℤ) = M * d s + δ k s) (K : Finset (Fin r)) {y : MvPowerSeries σ κ}
    (hy : solveCoreG d D y) :
    solveCoreFilt δ (insert k K) y =
      weightedPart (fun s => (d' s : ℝ)) ((M * D : ℕ) : ℝ) (solveCoreFilt δ K y) := by
  ext b
  rw [scaling_coeff_weightedPart, solveCoreFilt_coeff, solveCoreFilt_coeff]
  by_cases hb : MvPowerSeries.coeff b y = 0
  · simp [hb]
  have hD := hy b hb
  simp only [smul_eq_mul] at hD
  have hZ : (∑ s, (b s : ℤ) * (d' s : ℤ)) = M * D + ∑ s, (b s : ℤ) * δ k s := by
    simp only [hd', mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← hD]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hR : exponentWeight (fun s => (d' s : ℝ)) b = ((∑ s, (b s : ℤ) * (d' s : ℤ) : ℤ) : ℝ) := by
    simp [exponentWeight]
  rw [hR, hZ]
  have hiff : (((M * D : ℤ) + ∑ s, (b s : ℤ) * δ k s : ℤ) : ℝ) = ((M * D : ℕ) : ℝ) ↔
      ∑ s, (b s : ℤ) * δ k s = 0 := by
    constructor
    · intro h
      have h' : ((M * D : ℤ) + ∑ s, (b s : ℤ) * δ k s : ℤ) = ((M * D : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
    · intro h
      rw [h]
      push_cast
      ring
  by_cases hk : ∑ s, (b s : ℤ) * δ k s = 0
  · have : (((M * D : ℤ) + ∑ s, (b s : ℤ) * δ k s : ℤ) : ℝ) = ((M * D : ℕ) : ℝ) := hiff.2 hk
    rw [if_pos this]
    simp only [Finset.forall_mem_insert, hk, true_and]
  · have : ¬ ((((M * D : ℤ) + ∑ s, (b s : ℤ) * δ k s : ℤ) : ℝ) = ((M * D : ℕ) : ℝ)) :=
      fun h => hk (hiff.1 h)
    rw [if_neg this]
    simp only [Finset.forall_mem_insert, hk, false_and, if_false]

variable [Infinite κ]

private theorem solveCoreFilt_mem (v : Centre σ κ) {a : ℝ} (δ : Fin r → σ → ℤ) {d : σ → ℕ}
    {M D : ℕ} (d' : Fin r → σ → ℕ) (hd' : ∀ k s, (d' k s : ℤ) = M * d s + δ k s)
    (hst : ∀ k, ∀ t : κ, t ≠ 0 → ∀ g ∈ v.ideal a, weightedScale (d' k) t g ∈ v.ideal a)
    {y : MvPowerSeries σ κ} (hy : y ∈ v.ideal a) (hyd : solveCoreG d D y) (K : Finset (Fin r)) :
    solveCoreFilt δ K y ∈ v.ideal a := by
  classical
  induction K using Finset.induction_on with
  | empty => rwa [solveCoreFilt_empty]
  | insert k K _ ih =>
    rw [solveCoreFilt_insert δ (hd' k) K hyd]
    exact scaling_weightedPart_mem (d' k) ((v.ideal a).restrictScalars κ)
      (scaling_ideal_closed (v.ideal a)) (fun t ht g hg => hst k t ht g hg) ih (M * D)

private theorem solveCoreS_step (v : Centre σ κ) (e : σ → ℕ) (n : ℕ) {c₀ : MvPowerSeries σ κ}
    (hst : ∀ t : κ, t ≠ 0 → (∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale e t g ∈ v.ideal a) ∧
      weightedScale e t c₀ - t ^ n • c₀ ∈ v.ideal 1)
    {x : MvPowerSeries σ κ} (hx : x - c₀ ∈ v.ideal 1) :
    weightedPart (fun s => (e s : ℝ)) (n : ℝ) x - c₀ ∈ v.ideal 1 := by
  have hxs : ∀ t : κ, t ≠ 0 → weightedScale e t x - t ^ n • x ∈ v.ideal 1 := by
    intro t ht
    have hsub : weightedScale e t (x - c₀) = weightedScale e t x - weightedScale e t c₀ := by
      rw [← scalingScaleEquiv_apply e ht, ← scalingScaleEquiv_apply e ht,
        ← scalingScaleEquiv_apply e ht, map_sub]
    have h1 := (hst t ht).2
    have h2 := (hst t ht).1 1 _ hx
    have h3 : MvPowerSeries.C (σ := σ) (t ^ n) * (x - c₀) ∈ v.ideal 1 := Ideal.mul_mem_left _ _ hx
    have heq : weightedScale e t x - t ^ n • x = (weightedScale e t c₀ - t ^ n • c₀) +
        (weightedScale e t (x - c₀) - MvPowerSeries.C (σ := σ) (t ^ n) * (x - c₀)) := by
      rw [hsub]
      simp only [MvPowerSeries.smul_eq_C_mul]
      ring
    rw [heq]
    exact Ideal.add_mem _ h1 (Ideal.sub_mem _ h2 h3)
  have := scaling_sub_weightedPart_mem e n v (fun t ht => (hst t ht).1) hxs
  have e2 : weightedPart (fun s => (e s : ℝ)) (n : ℝ) x - c₀ =
      (x - c₀) - (x - weightedPart (fun s => (e s : ℝ)) (n : ℝ) x) := by ring
  rw [e2]
  exact Ideal.sub_mem _ hx this

private theorem solveCoreFilt_memc (v : Centre σ κ) (δ : Fin r → σ → ℤ) {d : σ → ℕ}
    {M D : ℕ} (d' : Fin r → σ → ℕ) (hd' : ∀ k s, (d' k s : ℤ) = M * d s + δ k s)
    {c₀ : MvPowerSeries σ κ}
    (hst : ∀ k, ∀ t : κ, t ≠ 0 → (∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale (d' k) t g ∈ v.ideal a) ∧
      weightedScale (d' k) t c₀ - t ^ (M * D) • c₀ ∈ v.ideal 1)
    {x : MvPowerSeries σ κ} (hx : x - c₀ ∈ v.ideal 1) (hxd : solveCoreG d D x) (K : Finset (Fin r)) :
    solveCoreFilt δ K x - c₀ ∈ v.ideal 1 := by
  classical
  induction K using Finset.induction_on with
  | empty => rwa [solveCoreFilt_empty]
  | insert k K _ ih =>
    rw [solveCoreFilt_insert δ (hd' k) K hxd]
    have := solveCoreS_step v (d' k) (M * D) (hst k) ih
    exact_mod_cast this

end Filter

section Restrict2

variable {ρ τ κ : Type*} [Fintype ρ] [Fintype τ] [Field κ] {M : Type*} [AddCommMonoid M]

private theorem solveCoreR_filt {r : ℕ} (δ : Fin r → ρ ⊕ τ → ℤ) (hδ : ∀ k s, δ k (Sum.inl s) = 0)
    (K : Finset (Fin r)) (y : MvPowerSeries (ρ ⊕ τ) κ) :
    MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) (solveCoreFilt δ K y) =
      MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ) y := by
  ext b
  rw [MvPowerSeries.coeff_killCompl, solveCoreFilt_coeff, MvPowerSeries.coeff_killCompl, if_pos]
  intro k _
  have := solveCoreR_sum_embDomain (τ := τ) (δ k) b
  simp only [nsmul_eq_mul, hδ, mul_zero, Finset.sum_const_zero] at this
  exact this

private theorem solveCoreR_rename_hom {δ : ρ ⊕ τ → M} {D : M} {y : MvPowerSeries ρ κ}
    (hy : solveCoreG (δ ∘ Sum.inl) D y) :
    solveCoreG δ D (MvPowerSeries.rename (R := κ) ⇑(Function.Embedding.inl : ρ ↪ ρ ⊕ τ) y) := by
  intro x hx
  by_cases hr : x ∈ Set.range (Finsupp.mapDomain ⇑(Function.Embedding.inl : ρ ↪ ρ ⊕ τ))
  · obtain ⟨x', rfl⟩ := hr
    rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename] at hx
    rw [← Finsupp.embDomain_eq_mapDomain, solveCoreR_sum_embDomain]
    exact hy x' hx
  · exact absurd (MvPowerSeries.coeff_rename_eq_zero _ y hr) hx

private theorem solveCoreR_surjective :
    Function.Surjective (MvPowerSeries.killCompl (R := κ) (Function.Embedding.inl : ρ ↪ ρ ⊕ τ)) :=
  fun y => ⟨MvPowerSeries.rename (R := κ) ⇑(Function.Embedding.inl : ρ ↪ ρ ⊕ τ) y,
    MvPowerSeries.killCompl_rename_app y⟩

end Restrict2

section FlatCore

variable {κ : Type*} [Field κ]

def solveCoreDeg {a b t : ℕ} (nY : Fin a → ℕ) (nE : Fin t → ℕ) : (Fin a ⊕ Fin b) ⊕ Fin t → ℕ :=
  Sum.elim (Sum.elim nY 0) nE

def solveCoreUEmbF (a b t : ℕ) : Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t :=
  Function.Embedding.inr.trans Function.Embedding.inl

theorem solveCore_flat {p : ℕ} [Fact p.Prime] [CharP κ p] [Infinite κ] {N₀ : ℕ} [NeZero N₀]
    (g : Gauge N₀) (hg : g.Good p) {a b t : ℕ} (hvars : a + b + t ≤ N₀) (nY : Fin a → ℕ)
    (hnY : ∀ j, 0 < nY j) (nE : Fin t → ℕ) (hnE : ∀ j, 0 < nE j) (N : ℕ) (hN : 0 < N)
    (w : Fin a → ℝ) (hw : ∀ j, (N : ℝ) * w j = nY j) (hw1 : ∀ j, w j ≤ 1) {m : ℕ}
    (F : MonicSystem (MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ) (Fin m))
    (hhom : ∀ i l, l ≤ F.deg →
      solveCoreHom (solveCoreDeg (b := b) nY nE) (l * N) ((F.f i).coeff (F.deg - l)))
    (hw0 : ∀ s, 0 ≤ Sum.elim w (0 : Fin b → ℝ) s)
    (hopt : (F.map (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)).toRingHom).IsOptimal g 0
        (Centre.standard (Sum.elim w (0 : Fin b → ℝ)) hw0))
    (hinv : F.inv g ≤ ENNReal.ofReal (g.psi w))
    {r : ℕ} (Δ : Fin r → Fin t → ℤ)
    (hΔ : ∀ k i n, solveCoreHomZ (Sum.elim (0 : Fin a ⊕ Fin b → ℤ) (Δ k)) ((F.f i).coeff n)) :
    ∃ (h : Fin a → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ)
      (c : Fin m → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ),
      (∀ j, MvPowerSeries.killCompl (R := κ) Function.Embedding.inl (h j) = 0 ∧
        solveCoreHom (solveCoreDeg (b := b) nY nE) (nY j) (h j) ∧
        ∀ k, solveCoreHomZ (Sum.elim (0 : Fin a ⊕ Fin b → ℤ) (Δ k)) (h j)) ∧
      (∀ i, MvPowerSeries.killCompl (R := κ) Function.Embedding.inl (c i) = 0 ∧
        solveCoreHom (solveCoreDeg (b := b) nY nE) N (c i) ∧
        ∀ k, solveCoreHomZ (Sum.elim (0 : Fin a ⊕ Fin b → ℤ) (Δ k)) (c i)) ∧
      ∀ i l, 1 ≤ l → l ≤ F.deg →
        ∃ P : MvPolynomial (Fin a) (MvPowerSeries (Fin b) κ),
          P.IsWeightedHomogeneous (fun j => nY j) (l * N) ∧
          (Polynomial.taylor (c i) (F.f i)).coeff (F.deg - l) =
            MvPolynomial.eval₂ (MvPowerSeries.rename (R := κ) (solveCoreUEmbF a b t)).toRingHom
              (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j) P := by
  classical

  set π := MvPowerSeries.killCompl (R := κ)
    (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) with hπdef
  set d : (Fin a ⊕ Fin b) ⊕ Fin t → ℕ := solveCoreDeg (b := b) nY nE with hd
  have hσ : Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin t) ≤ N₀ := by simp; omega
  have hρ : Fintype.card (Fin a ⊕ Fin b) + t ≤ N₀ := by simp; omega
  have hρ' : Fintype.card (Fin a ⊕ Fin b) ≤ N₀ := by simp; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwnn : ∀ j, 0 ≤ w j := fun j => by
    have h1 := hw j
    have h2 : (0 : ℝ) ≤ nY j := Nat.cast_nonneg _
    by_contra hneg
    push Not at hneg
    nlinarith

  have hψ0 : g.psi (Sum.elim w (0 : Fin b → ℝ)) = g.psi w :=
    g.psi_sum_elim_zero hwnn (by simp; omega)
  have hinv0 : (F.map π.toRingHom).inv g = ENNReal.ofReal (g.psi w) := by
    rw [← hopt.2]
    show ENNReal.ofReal (g.psi (Sum.elim w (0 : Fin b → ℝ))) = ENNReal.ofReal (g.psi w)
    rw [hψ0]

  obtain ⟨hle0, hchain⟩ := solveCore_chain g hg t hρ F
  have hFinv : F.inv g = ENNReal.ofReal (g.psi w) := le_antisymm hinv (hinv0 ▸ hle0)
  have hne : F.inv g ≠ ⊤ := by rw [hFinv]; exact ENNReal.ofReal_ne_top
  obtain ⟨c0, v, hoptF⟩ := F.exists_isOptimal g hg hσ hne
  obtain ⟨v', hv'opt, hv'I⟩ := hchain c0 v hoptF (by rw [hinv0, hFinv])
  have hpe := MonicSystem.IsOptimal.pairEquiv (F.map π.toRingHom) g hg hρ' hv'opt hopt
  have hmap : ∀ x, (Centre.standard (Sum.elim w (0 : Fin b → ℝ)) hw0).ideal x =
      (v.ideal x).map π.toRingHom := fun x => ((hpe.1 x).symm).trans (hv'I x)

  have hst := solveCore_isScalingStable g hg hσ F d N hhom hoptF
  set δ : Fin r → (Fin a ⊕ Fin b) ⊕ Fin t → ℤ := fun k => Sum.elim 0 (Δ k) with hδ
  have hδl : ∀ k s, δ k (Sum.inl s) = 0 := fun k s => rfl
  set M : ℕ := (∑ k, ∑ j, (Δ k j).natAbs) + 1 with hM
  have hMle : ∀ k j, ((Δ k j).natAbs : ℤ) ≤ M := by
    intro k j
    have h1 : (Δ k j).natAbs ≤ ∑ j', (Δ k j').natAbs :=
      Finset.single_le_sum (f := fun j' => (Δ k j').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j', (Δ k j').natAbs ≤ ∑ k', ∑ j', (Δ k' j').natAbs :=
      Finset.single_le_sum (f := fun k' => ∑ j', (Δ k' j').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    have : (Δ k j).natAbs ≤ M := by omega
    exact_mod_cast this
  set d' : Fin r → (Fin a ⊕ Fin b) ⊕ Fin t → ℕ := fun k s => ((M : ℤ) * d s + δ k s).toNat with hd'def
  have hd' : ∀ k s, (d' k s : ℤ) = M * d s + δ k s := by
    intro k s
    apply Int.toNat_of_nonneg
    rcases s with (j | j) | j
    · simp only [hδ, Sum.elim_inl, Pi.zero_apply, add_zero]
      positivity
    · simp only [hδ, Sum.elim_inl, Pi.zero_apply, add_zero]
      positivity
    · have h1 := hMle k j
      have h2 : (1 : ℤ) ≤ nE j := by exact_mod_cast hnE j
      have h3 : -((Δ k j).natAbs : ℤ) ≤ Δ k j := by
        rw [Int.natCast_natAbs]
        exact neg_abs_le _
      have h4 : (0 : ℤ) ≤ M := by positivity
      show 0 ≤ (M : ℤ) * (nE j : ℤ) + Δ k j
      nlinarith
  have hhom' : ∀ k i l, l ≤ F.deg → solveCoreHom (d' k) (l * (M * N)) ((F.f i).coeff (F.deg - l)) := by
    intro k i l hl bb hbb
    have h1 := hhom i l hl bb hbb
    have h2 := hΔ k i (F.deg - l) bb hbb
    have h3 : ((∑ s, bb s * d' k s : ℕ) : ℤ) = ((l * (M * N) : ℕ) : ℤ) := by
      push_cast
      simp only [hd', mul_add, Finset.sum_add_distrib]
      have h2' : ∑ s, (bb s : ℤ) * δ k s = 0 := h2
      rw [h2', add_zero]
      have h1' : ((∑ s, bb s * d s : ℕ) : ℤ) = ((l * N : ℕ) : ℤ) := by rw [h1]
      push_cast at h1'
      calc ∑ s, (bb s : ℤ) * ((M : ℤ) * (d s : ℤ)) = (M : ℤ) * ∑ s, (bb s : ℤ) * (d s : ℤ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by rw [h1']; ring
    exact_mod_cast h3
  have hst' := fun k => solveCore_isScalingStable g hg hσ F (d' k) (M * N) (hhom' k) hoptF

  have hc₁ : ∀ i, weightedPart (fun s => (d s : ℝ)) (N : ℝ) (c0 i) - c0 i ∈ v.ideal 1 := fun i =>
    solveCoreS_step v d N (fun t ht => ⟨(hst t ht).1, (hst t ht).2 i⟩) (by rw [sub_self]; exact zero_mem _)
  set c₂ : Fin m → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ := fun i =>
    solveCoreFilt δ Finset.univ (weightedPart (fun s => (d s : ℝ)) (N : ℝ) (c0 i)) with hc₂def
  have hc₂ : ∀ i, c₂ i - c0 i ∈ v.ideal 1 := fun i =>
    solveCoreFilt_memc v δ d' hd' (fun k t ht => ⟨(hst' k t ht).1, (hst' k t ht).2 i⟩) (hc₁ i)
      (solveCoreG_weightedPart d N _) Finset.univ
  have hc₂G : ∀ i, solveCoreG d N (c₂ i) := fun i =>
    solveCoreFilt_G δ Finset.univ (solveCoreG_weightedPart d N _)
  have hc₂Z : ∀ i k, solveCoreG (δ k) 0 (c₂ i) := fun i k => solveCoreFilt_zero δ k

  have hsurj : Function.Surjective π.toRingHom := solveCoreR_surjective
  have hYstd : ∀ j, (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin a ⊕ Fin b) κ) ∈
      (v.ideal (w j)).map π.toRingHom := fun j => by
    rw [← hmap]
    exact Centre.standard_X_mem_ideal (Sum.elim w (0 : Fin b → ℝ)) hw0 (Sum.inl j)
  choose z hz hπz using fun j => (Ideal.mem_map_iff_of_surjective π.toRingHom hsurj).1 (hYstd j)
  set Y' : Fin a → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ := fun j =>
    solveCoreFilt δ Finset.univ (weightedPart (fun s => (d s : ℝ)) (nY j : ℝ) (z j)) with hY'def
  have hY'mem : ∀ j, Y' j ∈ v.ideal (w j) := fun j =>
    solveCoreFilt_mem v δ d' hd' (fun k t ht g hg => (hst' k t ht).1 _ g hg)
      (scaling_weightedPart_mem d ((v.ideal (w j)).restrictScalars κ) (scaling_ideal_closed _)
        (fun t ht g hg => (hst t ht).1 _ g hg) (hz j) (nY j))
      (solveCoreG_weightedPart d (nY j) _) Finset.univ
  have hY'G : ∀ j, solveCoreG d (nY j) (Y' j) := fun j =>
    solveCoreFilt_G δ Finset.univ (solveCoreG_weightedPart d (nY j) _)
  have hY'Z : ∀ j k, solveCoreG (δ k) 0 (Y' j) := fun j k => solveCoreFilt_zero δ k
  have hπY' : ∀ j, π (Y' j) = MvPowerSeries.X (Sum.inl j) := by
    intro j
    rw [hY'def]
    dsimp only
    rw [hπdef, solveCoreR_filt δ hδl, solveCoreR_weightedPart, ← hπdef]
    have h1 : π (z j) = MvPowerSeries.X (Sum.inl j) := hπz j
    rw [h1]
    exact solveCoreG_weightedPart_eq (d := fun s => d (Sum.inl s)) (D := nY j)
      (solveCoreG_X (κ := κ) (fun s => d (Sum.inl s)) (Sum.inl j))
  set h : Fin a → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ := fun j =>
    Y' j - MvPowerSeries.X (Sum.inl (Sum.inl j)) with hhdef
  have hXY : ∀ j, MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j = Y' j := fun j => by
    rw [hhdef]; ring
  have hπh : ∀ j, π (h j) = 0 := by
    intro j
    rw [hhdef]
    dsimp only
    rw [map_sub, hπY', hπdef]
    rw [show (Sum.inl (Sum.inl j) : (Fin a ⊕ Fin b) ⊕ Fin t) =
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) (Sum.inl j) from rfl,
      MvPowerSeries.killCompl_X, sub_self]
  have hhG : ∀ j, solveCoreG d (nY j) (h j) := fun j =>
    solveCoreG_sub (hY'G j) (solveCoreG_X (κ := κ) d (Sum.inl (Sum.inl j)))
  have hhZ : ∀ j k, solveCoreG (δ k) 0 (h j) := fun j k =>
    solveCoreG_sub (hY'Z j k) (solveCoreG_X (κ := κ) (δ k) (Sum.inl (Sum.inl j)))

  set Ys : (Fin a ⊕ Fin b) ⊕ Fin t → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ :=
    Sum.elim (Sum.elim (fun j => MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
      (fun k => MvPowerSeries.X (Sum.inl (Sum.inr k)))) (fun i => MvPowerSeries.X (Sum.inr i))
    with hYsdef
  have hYs : IsParameters Ys := solveCore_isParameters h hπh
  set Ws : (Fin a ⊕ Fin b) ⊕ Fin t → ℝ := Sum.elim (Sum.elim w (0 : Fin b → ℝ)) (0 : Fin t → ℝ)
    with hWsdef
  have hWs0 : ∀ s, 0 ≤ Ws s := by
    rintro ((j | j) | j)
    · exact hwnn j
    · exact le_rfl
    · exact le_rfl
  set Cs : Centre ((Fin a ⊕ Fin b) ⊕ Fin t) κ := ⟨Ys, Ws, hYs, hWs0⟩ with hCsdef
  have hYsv : ∀ s, Ys s ∈ v.ideal (Ws s) := by
    rintro ((j | j) | j)
    · show MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j ∈ v.ideal (w j)
      rw [hXY]
      exact hY'mem j
    · rw [v.ideal_of_nonpos (a := Ws _) (le_of_eq rfl)]; exact Submodule.mem_top
    · rw [v.ideal_of_nonpos (a := Ws _) (le_of_eq rfl)]; exact Submodule.mem_top
  have hleC : ∀ x, Cs.ideal x ≤ v.ideal x := by
    intro x
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    exact v.ideal_antitone hβ (solveCoreI_familyMonomial_mem v hYsv β)
  have hψs : g.psi Ws = g.psi w := by
    rw [hWsdef, g.psi_sum_elim_zero hw0 (by simp; omega), hψ0]
  have hψv : g.psi v.w = g.psi w := by
    have h1 := hoptF.2
    rw [hFinv] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg v.nonneg) (g.psi_nonneg hwnn)).1 h1
  have hequiv : Cs.Equiv v :=
    solveCore_centre_equiv g hσ Cs v hleC (by show g.psi v.w ≤ g.psi Ws; rw [hψv, hψs])

  have hdW : ∀ s, (N : ℝ) * (Sum.elim w (0 : Fin b → ℝ)) s = (d (Sum.inl s) : ℝ) := by
    rintro (j | j)
    · exact hw j
    · simp [hd, solveCoreDeg]
  have hπc₂ : ∀ i, π (c₂ i) = weightedPart (Sum.elim w (0 : Fin b → ℝ)) 1 (π (c0 i)) := by
    intro i
    rw [hc₂def]
    dsimp only
    rw [hπdef, solveCoreR_filt δ hδl, solveCoreR_weightedPart, ← hπdef,
      scaling_weightedPart_nat (Sum.elim w (0 : Fin b → ℝ)) (fun s => d (Sum.inl s)) N hN hdW,
      div_self hNr.ne']
  have hπc₂mem : ∀ i, π (c₂ i) ∈ (Centre.standard (k := κ) (Sum.elim w (0 : Fin b → ℝ)) hw0).ideal
      ((1 : ℕ) : ℝ) := by
    intro i
    rw [hπc₂, Nat.cast_one]
    exact scaling_weightedPart_mem_standard (Sum.elim w (0 : Fin b → ℝ)) hw0 1 (π (c0 i))
  have hπc₂G : ∀ i, solveCoreG (fun s => d (Sum.inl s)) (1 * N) (π (c₂ i)) := fun i => by
    rw [one_mul]
    exact solveCoreR_hom (hc₂G i)
  have hY0 : ∀ s, solveCoreHom (fun s => d (Sum.inl s)) (d (Sum.inl s))
      ((Centre.standard (k := κ) (Sum.elim w (0 : Fin b → ℝ)) hw0).Y s) := fun s =>
    (solveCoreG_iff_hom _ _ _).1 (solveCoreG_X (κ := κ) (fun s => d (Sum.inl s)) s)
  have hW0 : ∀ s, (N : ℝ) * (Centre.standard (k := κ) (Sum.elim w (0 : Fin b → ℝ)) hw0).w s ≤
      (d (Sum.inl s) : ℝ) := fun s => le_of_eq (hdW s)
  choose tQ rQ hQeq hQprop using fun i => solveCore_decompose (fun s => d (Sum.inl s)) N hN
    (Centre.standard (k := κ) (Sum.elim w (0 : Fin b → ℝ)) hw0) hY0 hW0 1 (hπc₂mem i)
    ((solveCoreG_iff_hom _ _ _).1 (hπc₂G i))
  set ι := MvPowerSeries.rename (R := κ)
    ⇑(Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) with hιdef
  set Q : Fin m → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ := fun i =>
    ∑ β ∈ tQ i, ι (rQ i β) *
      familyMonomial Ys (Finsupp.embDomain (Function.Embedding.inl :
        Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β) with hQdef
  have hπYs : ∀ s, π (Ys (Sum.inl s)) = MvPowerSeries.X s := by
    rintro (j | j)
    · show π (MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j) = _
      rw [hXY, hπY']
    · show π (MvPowerSeries.X (Sum.inl (Sum.inr j))) = _
      rw [hπdef]
      exact MvPowerSeries.killCompl_X (e := (Function.Embedding.inl :
        Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)) (Sum.inr j)
  have hπfm : ∀ β : Fin a ⊕ Fin b →₀ ℕ, π (familyMonomial Ys (Finsupp.embDomain
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β)) =
      familyMonomial MvPowerSeries.X β := by
    intro β
    unfold familyMonomial
    rw [map_prod, Fintype.prod_sum_type]
    have h2 : ∀ i : Fin t, (Finsupp.embDomain (Function.Embedding.inl :
        Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β) (Sum.inr i) = 0 := fun i =>
      Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨s, hs⟩; cases hs)
    simp only [h2, pow_zero, map_one, Finset.prod_const_one, mul_one, map_pow]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hπYs s]
    congr 1
    exact Finsupp.embDomain_apply_self _ _ _
  have hπQ : ∀ i, π (Q i) = π (c₂ i) := by
    intro i
    rw [hQdef]
    dsimp only
    rw [map_sum, hQeq i]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, hπfm, hιdef, hπdef, MvPowerSeries.killCompl_rename_app]
    rfl
  have hewt : ∀ i, ∀ β ∈ tQ i, exponentWeight Ws (Finsupp.embDomain (Function.Embedding.inl :
      Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β) = 1 := by
    intro i β hβ
    have h1 := solveCoreR_sum_embDomain (τ := Fin t) Ws β
    simp only [nsmul_eq_mul] at h1
    simp only [exponentWeight]
    rw [h1]
    obtain ⟨hs1, hs2, -⟩ := hQprop i β hβ
    have h3 : (∑ s, (β s : ℝ) * Ws (Sum.inl s)) * N = ∑ s, (β s : ℝ) * (d (Sum.inl s) : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hβs : β s = 0
      · simp [hβs]
      · rw [hs2 s hβs]
        show (β s : ℝ) * (Sum.elim w (0 : Fin b → ℝ)) s * N =
          (β s : ℝ) * (N * (Sum.elim w (0 : Fin b → ℝ)) s)
        ring
    have h4 : ∑ s, (β s : ℝ) * (d (Sum.inl s) : ℝ) = (1 * N : ℕ) := by
      rw [← hs1]
      push_cast
      rfl
    rw [h4] at h3
    push_cast at h3
    field_simp at h3 ⊢
    linarith
  have hQmem : ∀ i, Q i ∈ Cs.ideal 1 := by
    intro i
    refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ ?_
    exact Cs.familyMonomial_mem_ideal (le_of_eq (hewt i β hβ).symm)
  have hYsG : ∀ s, solveCoreG d (d s) (Ys s) := by
    rintro ((j | j) | j)
    · show solveCoreG d (d (Sum.inl (Sum.inl j))) (MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
      rw [hXY]
      exact hY'G j
    · exact solveCoreG_X d _
    · exact solveCoreG_X d _
  have hYsZ : ∀ k s, solveCoreG (δ k) (δ k s) (Ys s) := by
    rintro k ((j | j) | j)
    · show solveCoreG (δ k) (δ k (Sum.inl (Sum.inl j))) (MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j)
      rw [hXY]
      exact hY'Z j k
    · exact solveCoreG_X (δ k) _
    · exact solveCoreG_X (δ k) _
  have hQG : ∀ i, solveCoreG d N (Q i) := by
    intro i
    refine solveCoreG_sum _ fun β hβ => ?_
    have h1 : solveCoreG d 0 (ι (rQ i β)) :=
      solveCoreR_rename_hom ((solveCoreG_iff_hom _ _ _).2 (hQprop i β hβ).2.2)
    have h2 := solveCoreG_familyMonomial hYsG (Finsupp.embDomain (Function.Embedding.inl :
      Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β)
    rw [solveCoreR_sum_embDomain] at h2
    have h3 : ∑ s, β s • d (Sum.inl s) = N := by
      have := (hQprop i β hβ).1
      simp only [smul_eq_mul]
      rw [this, one_mul]
    rw [h3] at h2
    have := solveCoreG_mul h1 h2
    rwa [zero_add] at this
  have hQZ : ∀ i k, solveCoreG (δ k) 0 (Q i) := by
    intro i k
    refine solveCoreG_sum _ fun β _ => ?_
    have h1 : solveCoreG (δ k) 0 (ι (rQ i β)) := by
      apply solveCoreR_rename_hom
      intro x _
      simp [hδl]
    have h2 := solveCoreG_familyMonomial (hYsZ k) (Finsupp.embDomain (Function.Embedding.inl :
      Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) β)
    rw [solveCoreR_sum_embDomain] at h2
    simp only [hδl, smul_zero, Finset.sum_const_zero] at h2
    have := solveCoreG_mul h1 h2
    rwa [zero_add] at this
  set c₃ : Fin m → MvPowerSeries ((Fin a ⊕ Fin b) ⊕ Fin t) κ := fun i => c₂ i - Q i with hc₃def
  have hc₃ : ∀ i, c₃ i - c0 i ∈ v.ideal 1 := by
    intro i
    have e : c₃ i - c0 i = (c₂ i - c0 i) - Q i := by rw [hc₃def]; ring
    rw [e]
    exact Ideal.sub_mem _ (hc₂ i) (hleC 1 (hQmem i))
  have hπc₃ : ∀ i, π (c₃ i) = 0 := fun i => by
    rw [hc₃def]
    dsimp only
    rw [map_sub, hπQ, sub_self]
  have hc₃G : ∀ i, solveCoreG d N (c₃ i) := fun i => solveCoreG_sub (hc₂G i) (hQG i)
  have hc₃Z : ∀ i k, solveCoreG (δ k) 0 (c₃ i) := fun i k => solveCoreG_sub (hc₂Z i k) (hQZ i k)

  have hadm : F.Admissible c₃ v := admissible_of_sub_mem F hoptF.1 hc₃
  have hadmS : F.Admissible c₃ Cs := by
    refine ⟨?_, fun i l hl1 hl => by rw [hequiv l]; exact hadm.2 i l hl1 hl⟩
    rintro ((j | j) | j)
    · exact hw1 j
    · exact zero_le_one
    · exact zero_le_one
  have hYsHom : ∀ s, solveCoreHom d (d s) (Cs.Y s) := fun s => (solveCoreG_iff_hom _ _ _).1 (hYsG s)
  have hWsle : ∀ s, (N : ℝ) * Cs.w s ≤ (d s : ℝ) := by
    rintro ((j | j) | j)
    · exact le_of_eq (hw j)
    · show (N : ℝ) * 0 ≤ _
      rw [mul_zero]; exact Nat.cast_nonneg _
    · show (N : ℝ) * 0 ≤ _
      rw [mul_zero]; exact Nat.cast_nonneg _
  have hd0 : ∀ s, d s = 0 → s ∈ Set.range (solveCoreUEmbF a b t) := by
    rintro ((j | j) | j) hs
    · exact absurd hs (hnY j).ne'
    · exact ⟨j, rfl⟩
    · exact absurd hs (hnE j).ne'
  refine ⟨h, c₃, fun j => ⟨hπh j, (solveCoreG_iff_hom _ _ _).1 (hhG j),
    fun k => (solveCoreG_iff_homZ _ _).1 (hhZ j k)⟩,
    fun i => ⟨hπc₃ i, (solveCoreG_iff_hom _ _ _).1 (hc₃G i),
    fun k => (solveCoreG_iff_homZ _ _).1 (hc₃Z i k)⟩, ?_⟩
  intro i l hl1 hl
  have hGmem := hadmS.2 i l hl1 hl
  have hGG : solveCoreG d (l * N) ((Polynomial.taylor (c₃ i) (F.f i)).coeff (F.deg - l)) :=
    solveCoreT_hom (F.f i) (le_of_eq (F.natDegree_eq i))
      (fun l' hl' => (solveCoreG_iff_hom _ _ _).2 (hhom i l' hl')) (hc₃G i) hl
  obtain ⟨tt, rr, hGeq, hprop⟩ := solveCore_decompose d N hN Cs hYsHom hWsle l hGmem
    ((solveCoreG_iff_hom _ _ _).1 hGG)
  have hrr : ∀ β ∈ tt, MvPowerSeries.rename (R := κ) ⇑(solveCoreUEmbF a b t)
      (MvPowerSeries.killCompl (R := κ) (solveCoreUEmbF a b t) (rr β)) = rr β := fun β hβ =>
    solveCore_rename_killCompl (solveCoreUEmbF a b t) d hd0 (hprop β hβ).2.2
  have hβE : ∀ β ∈ tt, ∀ i : Fin t, β (Sum.inr i) = 0 := by
    intro β hβ i
    by_contra hne
    have h1 := (hprop β hβ).2.1 (Sum.inr i) hne
    have h2 : (0 : ℝ) < nE i := by exact_mod_cast hnE i
    have h3 : Cs.w (Sum.inr i) = 0 := rfl
    rw [h3, mul_zero] at h1
    have h4 : (d (Sum.inr i) : ℝ) = nE i := rfl
    rw [h4] at h1
    linarith
  refine ⟨∑ β ∈ tt, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun j => β (Sum.inl (Sum.inl j)))
      (MvPowerSeries.killCompl (R := κ) (solveCoreUEmbF a b t) (rr β) *
        ∏ k, MvPowerSeries.X k ^ β (Sum.inl (Sum.inr k))), ?_, ?_⟩
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun β hβ => ?_
    refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun i c => c • nY i) (fun i => zero_smul ℕ _)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
    have h1 := (hprop β hβ).1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    simp only [hβE β hβ, zero_mul, Finset.sum_const_zero, add_zero] at h1
    have h2 : ∀ k : Fin b, d (Sum.inl (Sum.inr k)) = 0 := fun k => rfl
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero] at h1
    exact h1
  · rw [hGeq, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_prod, map_pow, hrr β hβ]
    unfold familyMonomial
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hβE β hβ, pow_zero, Finset.prod_const_one, mul_one]
    have hX : ∀ k : Fin b, MvPowerSeries.rename (R := κ) ⇑(solveCoreUEmbF a b t)
        (MvPowerSeries.X k) = MvPowerSeries.X (Sum.inl (Sum.inr k)) := fun k =>
      MvPowerSeries.rename_X _ k
    simp only [hX]
    show rr β * ((∏ j, (MvPowerSeries.X (Sum.inl (Sum.inl j)) + h j) ^ β (Sum.inl (Sum.inl j))) *
      ∏ k, MvPowerSeries.X (Sum.inl (Sum.inr k)) ^ β (Sum.inl (Sum.inr k))) = _
    ring

end FlatCore

end LargeCharacteristic.Mixed

end
