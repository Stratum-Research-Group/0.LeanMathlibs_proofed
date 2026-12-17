import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

section Copied

variable {K : Type u} [Field K] {σ : Type v}

open Classical in

noncomputable def divXCofactor' (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun m => haveI : Nonempty σ := ⟨i⟩
    if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
      coeff (m + Finsupp.single i 1) f else 0

open Classical in
lemma coeff_divXCofactor' (f : MvPowerSeries σ K) (i : σ) (m : σ →₀ ℕ) :
    coeff m (divXCofactor' f i) = haveI : Nonempty σ := ⟨i⟩
      if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
        coeff (m + Finsupp.single i 1) f else 0 := rfl

lemma eq_sum_X_mul_divXCofactor' [Fintype σ] (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * divXCofactor' f i := by
  classical
  ext n
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, _root_.one_mul, coeff_divXCofactor']
  by_cases hn : n = 0
  · subst hn
    have : ∀ i : σ, ¬ Finsupp.single i 1 ≤ (0 : σ →₀ ℕ) := fun i h => by
      have := h i; simp at this
    simp only [this, if_false, Finset.sum_const_zero]
    simpa using hf
  · obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ n.support := Finsupp.support_nonempty_iff.mpr hn
    haveI : Nonempty σ := ⟨i0⟩
    set e := Classical.epsilon (fun j => j ∈ n.support) with he
    have hem : e ∈ n.support := Classical.epsilon_spec ⟨i0, hi0⟩
    have key : ∀ i : σ, (if Finsupp.single i 1 ≤ n then
        (haveI : Nonempty σ := ⟨i⟩
          if Classical.epsilon (fun j => j ∈ (n - Finsupp.single i 1 + Finsupp.single i 1).support) = i then
            coeff (n - Finsupp.single i 1 + Finsupp.single i 1) f else 0) else 0) =
        if e = i then coeff n f else 0 := by
      intro i
      by_cases hle : Finsupp.single i 1 ≤ n
      · rw [if_pos hle, tsub_add_cancel_of_le hle]
      · rw [if_neg hle, if_neg]
        rintro rfl
        apply hle
        intro j
        by_cases hj : j = e
        · subst hj; simp only [Finsupp.single_eq_same]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hem)
        · simp [Finsupp.single_eq_of_ne hj]
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_ite_eq]
    simp

theorem mem_span_range_X_pow_of_coeff_eq_zero [Fintype σ] (N : ℕ) :
    ∀ f : MvPowerSeries σ K, (∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [eq_sum_X_mul_divXCofactor' f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ ?_)
    intro m hm
    rw [coeff_divXCofactor']
    split_ifs
    · apply hf
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem maximalIdeal_eq_ideal_span_X [Fintype σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ K) = Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  apply le_antisymm
  · intro f hf
    have h0 : constantCoeff f = 0 := by
      by_contra h
      exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    simpa using mem_span_range_X_pow_of_coeff_eq_zero 1 f (fun n hn => by
      have : n = 0 := (Finsupp.degree_eq_zero_iff n).mp (by omega)
      subst this; simpa using h0)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp

end Copied

section Basics

variable {K : Type u} [Field K] {σ : Type v}

theorem constantCoeff_eq_zero_of_mem_maximalIdeal {f : MvPowerSeries σ K}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) : constantCoeff f = 0 := by
  by_contra h
  exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))

theorem mem_maximalIdeal_of_constantCoeff_eq_zero {f : MvPowerSeries σ K} (hf : constantCoeff f = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, hf]
  exact not_isUnit_zero

theorem coeff_eq_zero_of_degree_lt_of_mem_maximalIdeal_pow (N : ℕ) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N, ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = 0 := by
  classical
  induction N with
  | zero => intro f _ e he; omega
  | succ N ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb e he
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      by_cases hp : pq.1 = 0
      · rw [hp, coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_mem_maximalIdeal ha, MulZeroClass.zero_mul]
      · have h1 : pq.1.degree ≠ 0 := fun h => hp ((Finsupp.degree_eq_zero_iff _).mp h)
        have h2 : pq.2.degree < N := by
          have := map_add Finsupp.degree pq.1 pq.2
          rw [hpq] at this; omega
        rw [ih b hb pq.2 h2, MulZeroClass.mul_zero]
    · intro x y hx hy e he
      rw [map_add, hx e he, hy e he, add_zero]

theorem eq_single_one_of_degree_eq_one (e : σ →₀ ℕ) (he : e.degree = 1) : ∃ i, e = Finsupp.single i 1 := by
  classical
  have hne : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hle : Finsupp.single i 1 ≤ e := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Finsupp.single_eq_same]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    · simp [Finsupp.single_eq_of_ne hj]
  refine ⟨i, ?_⟩
  have hsum : e = Finsupp.single i 1 + (e - Finsupp.single i 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree hsum
  rw [map_add, Finsupp.degree_single] at hd
  have h0 : (e - Finsupp.single i 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h0
  calc e = Finsupp.single i 1 + (e - Finsupp.single i 1) := hsum
    _ = Finsupp.single i 1 := by rw [h0, add_zero]

theorem sub_sum_linear_coeff_smul_X_mem_sq [Fintype σ] (a : MvPowerSeries σ K)
    (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    a - ∑ i, coeff (Finsupp.single i 1) a • (X i : MvPowerSeries σ K) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  classical
  rw [maximalIdeal_eq_ideal_span_X]
  apply mem_span_range_X_pow_of_coeff_eq_zero
  intro e he
  rw [map_sub, map_sum]
  simp_rw [coeff_smul, coeff_X]
  by_cases h0 : e.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff e).mp h0, coeff_zero_eq_constantCoeff_apply, constantCoeff_eq_zero_of_mem_maximalIdeal ha,
      zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg, MulZeroClass.mul_zero]
    intro h
    have := congrArg (fun e : σ →₀ ℕ => e x) h
    simp at this
  · obtain ⟨j, rfl⟩ := eq_single_one_of_degree_eq_one e (by omega)
    simp [Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

end Basics

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem derivation_mapsTo_maximalIdeal_pow (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (j : ℕ) : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j,
      D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j := by
  induction j with
  | zero => intro f _; simp
  | succ j ih =>
    intro f hf
    rw [pow_succ'] at hf ⊢
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_mul ha (ih b hb)) ?_
      rw [mul_comm b]; exact Ideal.mul_mem_mul (hD a ha) hb
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem derivation_iterate_mapsTo_maximalIdeal_pow (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (j k : ℕ) : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j,
      (⇑D)^[k] f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ j := by
  induction k with
  | zero => intro f hf; exact hf
  | succ k ih => intro f hf; rw [Function.iterate_succ_apply']; exact derivation_mapsTo_maximalIdeal_pow D hD j _ (ih f hf)

theorem derivation_iterate_add (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (j : ℕ) (x y : MvPowerSeries σ K) :
    (⇑D)^[j] (x + y) = (⇑D)^[j] x + (⇑D)^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem derivation_iterate_mul (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (n : ℕ) (a b : MvPowerSeries σ K) :
    (⇑D)^[n] (a * b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • ((⇑D)^[ij.1] a * (⇑D)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n,
      Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, Derivation.leibniz, smul_eq_mul, nsmul_add, Finset.sum_add_distrib,
      Function.iterate_succ_apply']
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ij hij => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm, mul_comm]

theorem linearPartMatrix_apply_eq_coeff (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (i j : σ) :
    linearPartMatrix K D i j = coeff (Finsupp.single j 1) (D (X i)) := by
  unfold linearPartMatrix
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  simp

noncomputable def degreeOneCoeffs (f : MvPowerSeries σ K) : σ → K := fun i => coeff (Finsupp.single i 1) f

theorem degreeOneCoeffs_eq_zero_of_mem_sq (f : MvPowerSeries σ K) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2) :
    degreeOneCoeffs f = 0 :=
  funext fun i => coeff_eq_zero_of_degree_lt_of_mem_maximalIdeal_pow 2 f hf _ (by rw [Finsupp.degree_single]; omega)

theorem mem_sq_of_degreeOneCoeffs_eq_zero (f : MvPowerSeries σ K) (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (h : degreeOneCoeffs f = 0) : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
  have h' : ∀ i, coeff (Finsupp.single i 1) f = 0 := fun i => congrFun h i
  simpa [h'] using sub_sum_linear_coeff_smul_X_mem_sq f hf

theorem degreeOneCoeffs_derivation_apply (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (a : MvPowerSeries σ K) (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    degreeOneCoeffs (D a) = Matrix.vecMul (degreeOneCoeffs a) (linearPartMatrix K D) := by
  have h4 := degreeOneCoeffs_eq_zero_of_mem_sq _ (derivation_mapsTo_maximalIdeal_pow D hD 2 _ (sub_sum_linear_coeff_smul_X_mem_sq a ha))
  funext j
  have := congrFun h4 j
  simp only [degreeOneCoeffs, map_sub, map_sum, Derivation.map_smul, coeff_smul, Pi.zero_apply, sub_eq_zero] at this
  show coeff (Finsupp.single j 1) (D a) = _
  rw [this]
  simp only [degreeOneCoeffs, Matrix.vecMul, dotProduct, linearPartMatrix_apply_eq_coeff]

theorem degreeOneCoeffs_derivation_iterate (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (a : MvPowerSeries σ K) (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (k : ℕ) :
    degreeOneCoeffs ((⇑D)^[k] a) = Matrix.vecMul (degreeOneCoeffs a) (linearPartMatrix K D ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : (⇑D)^[k] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      simpa using derivation_iterate_mapsTo_maximalIdeal_pow D hD 1 k a (by simpa using ha)
    rw [Function.iterate_succ_apply', degreeOneCoeffs_derivation_apply D hD _ hm, ih, Matrix.vecMul_vecMul, pow_succ]

theorem exists_iterate_raises_order_of_iterate_mem_sq (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (r : ℕ) (hr : ∀ a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      (⇑D)^[r] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2) :
    ∀ k : ℕ, ∃ N, ∀ j ≥ N, ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k,
      (⇑D)^[j] f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨1, fun j hj f _ => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hf : D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
      have hsplit : f = algebraMap K (MvPowerSeries σ K) (constantCoeff f) +
          (f - algebraMap K (MvPowerSeries σ K) (constantCoeff f)) := by ring
      rw [hsplit, map_add, Derivation.map_algebraMap, zero_add]
      apply hD
      apply mem_maximalIdeal_of_constantCoeff_eq_zero
      rw [map_sub, ← MvPowerSeries.c_eq_algebraMap, constantCoeff_C, sub_self]
    simpa using derivation_iterate_mapsTo_maximalIdeal_pow D hD 1 j _ (by simpa using hf)
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨r + N, fun j hj f hf => ?_⟩
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on (C := fun f => (⇑D)^[j] f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ (k + 1 + 1)) hf ?_ ?_
    · intro a ha b hb
      rw [derivation_iterate_mul]
      refine Ideal.sum_mem _ fun pq hpq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
      refine Submodule.smul_of_tower_mem _ _ ?_
      by_cases hp : r ≤ pq.1
      · have h1 : (⇑D)^[pq.1] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
          obtain ⟨t, ht⟩ : ∃ t, pq.1 = t + r := ⟨pq.1 - r, by omega⟩
          rw [ht, Function.iterate_add_apply]
          exact derivation_iterate_mapsTo_maximalIdeal_pow D hD 2 t _ (hr a ha)
        have h2 := derivation_iterate_mapsTo_maximalIdeal_pow D hD k pq.2 b hb
        rw [show k + 1 + 1 = 2 + k by omega, pow_add]
        exact Ideal.mul_mem_mul h1 h2
      · have h1 : (⇑D)^[pq.1] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) := by
          simpa using derivation_iterate_mapsTo_maximalIdeal_pow D hD 1 pq.1 a (by simpa using ha)
        have h2 := hN pq.2 (by omega) b hb
        rw [pow_succ' _ (k + 1)]
        exact Ideal.mul_mem_mul h1 h2
    · intro x y hx hy
      rw [derivation_iterate_add]; exact add_mem hx hy

theorem exists_iterate_apply_mem_maximalIdeal_pow (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), D f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K))
    (r : ℕ) (hr : ∀ a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      (⇑D)^[r] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2) :
    ∀ n : ℕ, ∃ M, ∀ f : MvPowerSeries σ K, (⇑D)^[M] f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨0, fun f => by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN⟩ := exists_iterate_raises_order_of_iterate_mem_sq D hD r hr n
    exact ⟨N + M, fun f => by rw [Function.iterate_add_apply]; exact hN N le_rfl _ (hM f)⟩

end Main

variable (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ]

theorem isNilpotent_induced_of_isNilpotent_linearPartMatrix (X₀ : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hX : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K), X₀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K)) :
    (IsNilpotent (linearPartMatrix K X₀) → ∀ (n : ℕ)
      (τ : Module.End K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n)),
      InducesOnQuotient K σ (IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) X₀ τ → IsNilpotent τ) := by
  intro hnil n τ hτ
  obtain ⟨r, hr⟩ := hnil
  have hr' : ∀ a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K),
      (⇑X₀)^[r] a ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ 2 := by
    intro a ha
    apply mem_sq_of_degreeOneCoeffs_eq_zero
    · simpa using derivation_iterate_mapsTo_maximalIdeal_pow X₀ hX 1 r a (by simpa using ha)
    · rw [degreeOneCoeffs_derivation_iterate X₀ hX a ha, hr, Matrix.vecMul_zero]
  obtain ⟨M, hM⟩ := exists_iterate_apply_mem_maximalIdeal_pow X₀ hX r hr' n
  have key : ∀ k (f : MvPowerSeries σ K), (τ ^ k) (Submodule.Quotient.mk f) = Submodule.Quotient.mk ((⇑X₀)^[k] f) := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, hτ, ih, ← Function.iterate_succ_apply]
  refine ⟨M, LinearMap.ext fun q => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [key, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact hM f

end Foliation.CodimOne.ClosedForms
