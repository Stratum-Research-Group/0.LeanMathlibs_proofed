import Mathlib

universe u v

open MvPowerSeries

namespace Foliation.CodimOne.PowerSeries

variable {K : Type u} [Field K] {σ : Type v}

open Classical in

noncomputable def quotientByVar (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun m => haveI : Nonempty σ := ⟨i⟩
    if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
      coeff (m + Finsupp.single i 1) f else 0

open Classical in
lemma coeff_quotientByVar (f : MvPowerSeries σ K) (i : σ) (m : σ →₀ ℕ) :
    coeff m (quotientByVar f i) = haveI : Nonempty σ := ⟨i⟩
      if Classical.epsilon (fun j => j ∈ (m + Finsupp.single i 1).support) = i then
        coeff (m + Finsupp.single i 1) f else 0 := rfl

lemma eq_sum_X_mul_quotientByVar [Fintype σ] (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * quotientByVar f i := by
  classical
  ext n
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, _root_.one_mul, coeff_quotientByVar]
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

theorem mem_pow_span_X_of_coeff_eq_zero [Fintype σ] (N : ℕ) :
    ∀ f : MvPowerSeries σ K, (∀ n : σ →₀ ℕ, n.degree < N → coeff n f = 0) →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) ^ N := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by simp)
    rw [eq_sum_X_mul_quotientByVar f h0, pow_succ']
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ ?_)
    intro m hm
    rw [coeff_quotientByVar]
    split_ifs
    · apply hf
      rw [map_add, Finsupp.degree_single]; omega
    · rfl

theorem maximalIdeal_eq_span_X [Fintype σ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ K) = Ideal.span (Set.range (X : σ → MvPowerSeries σ K)) := by
  apply le_antisymm
  · intro f hf
    have h0 : constantCoeff f = 0 := by
      by_contra h
      exact (IsLocalRing.mem_maximalIdeal _).mp hf (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    simpa using mem_pow_span_X_of_coeff_eq_zero 1 f (fun n hn => by
      have : n = 0 := (Finsupp.degree_eq_zero_iff n).mp (by omega)
      subst this; simpa using h0)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp

theorem sub_truncTotal_mem_pow [Fintype σ] (N : ℕ) (f : MvPowerSeries σ K) :
    f - (truncTotal N f : MvPowerSeries σ K) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ^ N := by
  rw [maximalIdeal_eq_span_X]
  apply mem_pow_span_X_of_coeff_eq_zero
  intro n hn
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hn, sub_self]

end Foliation.CodimOne.PowerSeries
