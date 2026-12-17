import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.ClosedForms

variable {K : Type u} [Field K] {σ : Type v}

theorem aeval_C_mul_X_pow_succ {A : Type*} [Ring A] [Algebra K A] (T : A) (a : K) (n : ℕ) :
    Polynomial.aeval T (Polynomial.C a * Polynomial.X ^ (n + 1)) =
      Polynomial.aeval T (Polynomial.C a * Polynomial.X ^ n) * T := by
  rw [pow_succ, ← _root_.mul_assoc, map_mul, Polynomial.aeval_X]

theorem mem_maximalIdeal_iff_constantCoeff_eq_zero (f : MvPowerSeries σ K) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

open Classical in

noncomputable def divXCofactor (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun m => haveI : Nonempty σ := ⟨i⟩
    if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
      coeff (m + Finsupp.single i 1) f else 0

open Classical in
lemma coeff_divXCofactor (f : MvPowerSeries σ K) (i : σ) (m : σ →₀ ℕ) :
    coeff m (divXCofactor f i) = haveI : Nonempty σ := ⟨i⟩
      if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
        coeff (m + Finsupp.single i 1) f else 0 := rfl

lemma eq_sum_X_mul_divXCofactor [Fintype σ] (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * divXCofactor f i := by
  classical
  ext n
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, _root_.one_mul, coeff_divXCofactor]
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

theorem mem_span_X_pow_of_coeff_eq_zero_of_degree_lt [Fintype σ] (N : ℕ) :
    ∀ f : MvPowerSeries σ K, (∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [eq_sum_X_mul_divXCofactor f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ ?_)
    intro m hm
    rw [coeff_divXCofactor]
    split_ifs
    · apply hf
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem maximalIdeal_eq_span_range_X [Fintype σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ K) = Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  apply le_antisymm
  · intro f hf
    have h0 : constantCoeff f = 0 := (mem_maximalIdeal_iff_constantCoeff_eq_zero f).1 hf
    simpa using mem_span_X_pow_of_coeff_eq_zero_of_degree_lt 1 f (fun n hn => by
      have : n = 0 := (Finsupp.degree_eq_zero_iff n).mp (by omega)
      subst this; simpa using h0)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal_iff_constantCoeff_eq_zero]
    simp

theorem mem_maximalIdeal_pow_of_coeff_eq_zero [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K)
    (hf : ∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_range_X]; exact mem_span_X_pow_of_coeff_eq_zero_of_degree_lt N f hf

theorem coeff_eq_zero_of_mem_maximalIdeal_pow (N : ℕ) : ∀ (f : MvPowerSeries σ K),
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N → ∀ e : σ →₀ ℕ, e.degree < N → coeff e f = 0 := by
  classical
  induction N with
  | zero => intro f _ e he; omega
  | succ N ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb e he
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 = 0
      · rw [h1, coeff_zero_eq_constantCoeff_apply, (mem_maximalIdeal_iff_constantCoeff_eq_zero a).1 ha, MulZeroClass.zero_mul]
      · have h1' : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
        have h2 : p.2.degree < N := by
          have := congrArg Finsupp.degree hp
          rw [map_add] at this
          omega
        rw [ih b hb p.2 h2, MulZeroClass.mul_zero]
    · intro x y hx hy e he
      rw [map_add, hx e he, hy e he, add_zero]

theorem eq_zero_of_forall_mem_maximalIdeal_pow (f : MvPowerSeries σ K)
    (hf : ∀ n : ℕ, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) : f = 0 := by
  ext e
  rw [map_zero]
  exact coeff_eq_zero_of_mem_maximalIdeal_pow (e.degree + 1) f (hf _) e (by omega)

theorem exists_limit_of_sub_mem_maximalIdeal_pow [Fintype σ] (a : ℕ → MvPowerSeries σ K)
    (ha : ∀ k, a (k + 1) - a k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k) :
    ∃ z : MvPowerSeries σ K, ∀ k, z - a k ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ k := by
  have hmono : ∀ l k, l ≤ k → a k - a l ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ l := by
    intro l k hlk
    induction k, hlk using Nat.le_induction with
    | base => simp
    | succ k hlk ih =>
      have : a (k + 1) - a l = (a (k + 1) - a k) + (a k - a l) := by ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right hlk (ha k)) ih
  obtain ⟨z, hz⟩ : ∃ z : MvPowerSeries σ K, ∀ e, coeff e z = coeff e (a (e.degree + 1)) :=
    ⟨fun e => coeff e (a (e.degree + 1)), fun e => rfl⟩
  refine ⟨z, fun k => ?_⟩
  apply mem_maximalIdeal_pow_of_coeff_eq_zero
  intro e he
  have h := coeff_eq_zero_of_mem_maximalIdeal_pow _ _ (hmono (e.degree + 1) k (by omega)) e (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, hz, h, sub_self]

theorem finiteDimensional_quotient_maximalIdeal_pow [Fintype σ] (n : ℕ) :
    FiniteDimensional K (MvPowerSeries σ K ⧸ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n) := by
  classical
  set s := (Finsupp.finite_of_degree_lt (σ := σ) n).toFinset with hs
  set P := IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ n
  refine Module.finite_def.2 ⟨s.image (fun x => Submodule.Quotient.mk (p := P) (monomial x (1 : K))), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective P y
  have hmem : f - ∑ x ∈ s, monomial x (coeff x f) ∈ P := by
    apply mem_maximalIdeal_pow_of_coeff_eq_zero
    intro e he
    have hes : e ∈ s := by rw [hs, Set.Finite.mem_toFinset]; exact he
    rw [map_sub, map_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq s e, if_pos hes, sub_self]
  have heq : (Submodule.Quotient.mk f : MvPowerSeries σ K ⧸ P) =
      Submodule.Quotient.mk (∑ x ∈ s, monomial x (coeff x f)) :=
    (Submodule.Quotient.eq P).2 hmem
  rw [heq, ← Submodule.mkQ_apply, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  have : (monomial x (coeff x f) : MvPowerSeries σ K) = coeff x f • monomial x (1 : K) := by
    rw [← map_smul, smul_eq_mul, _root_.mul_one]
  rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by
    rw [Finset.coe_image]; exact ⟨x, hx, rfl⟩))

end Foliation.CodimOne.ClosedForms
