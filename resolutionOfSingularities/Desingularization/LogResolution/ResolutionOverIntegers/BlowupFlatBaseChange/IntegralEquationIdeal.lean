import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.IntegralOverIdealDvrCriterionDefs

namespace Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

variable {R : Type*} [CommRing R]

def integralEquationIdeal (I : Ideal R) (h : R) (n : ℕ) : Ideal R where
  carrier := {x | ∃ c : ℕ → R, (∀ j < n, c j ∈ I ^ (n - j)) ∧ x = ∑ j ∈ Finset.range n, c j * h ^ j}
  add_mem' := by
    rintro x y ⟨c, hc, rfl⟩ ⟨e, he, rfl⟩
    refine ⟨fun j => c j + e j, fun j hj => Ideal.add_mem _ (hc j hj) (he j hj), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  zero_mem' := ⟨fun _ => 0, fun j _ => Ideal.zero_mem _, by simp⟩
  smul_mem' := by
    rintro r x ⟨c, hc, rfl⟩
    refine ⟨fun j => r * c j, fun j hj => Ideal.mul_mem_left _ r (hc j hj), ?_⟩
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem integralEquationIdeal_mul_ideal_le_succ (I : Ideal R) (h : R) (n : ℕ) :
    integralEquationIdeal I h n * I ≤ integralEquationIdeal I h (n + 1) := by
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun j => if j < n then c j * y else 0, fun j hj => ?_, ?_⟩
  · by_cases h' : j < n
    · simp only [if_pos h']
      have : n + 1 - j = (n - j) + 1 := by omega
      rw [this, pow_succ]
      exact Ideal.mul_mem_mul (hc j h') hy
    · simp only [if_neg h']
      exact Ideal.zero_mem _
  · rw [Finset.sum_range_succ]
    beta_reduce
    rw [if_neg (lt_irrefl n), zero_mul, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
    ring

theorem integralEquationIdeal_mul_span_le_succ (I : Ideal R) (h : R) (n : ℕ) :
    integralEquationIdeal I h n * Ideal.span {h} ≤ integralEquationIdeal I h (n + 1) := by
  refine Ideal.mul_le.mpr fun x hx y hy => ?_
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  refine ⟨fun j => if j = 0 then 0 else c (j - 1) * s, fun j hj => ?_, ?_⟩
  · by_cases h' : j = 0
    · simp only [if_pos h']
      exact Ideal.zero_mem _
    · simp only [if_neg h']
      have : n + 1 - j = n - (j - 1) := by omega
      rw [this]
      exact Ideal.mul_mem_right _ _ (hc (j - 1) (by omega))
  · rw [Finset.sum_range_succ']
    beta_reduce
    rw [if_pos rfl, zero_mul, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, pow_succ]
    ring

theorem mul_sup_span_pow_le_integralEquationIdeal (I : Ideal R) (h : R) (d : ℕ) :
    I * (I ⊔ Ideal.span {h}) ^ d ≤ integralEquationIdeal I h (d + 1) := by
  induction d with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    intro x hx
    refine ⟨fun j => if j = 0 then x else 0, fun j hj => ?_, ?_⟩
    · have : j = 0 := by omega
      subst this
      simpa using hx
    · simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, Ideal.mul_sup]
    exact sup_le ((Ideal.mul_mono_left ih).trans (integralEquationIdeal_mul_ideal_le_succ I h (d + 1)))
      ((Ideal.mul_mono_left ih).trans (integralEquationIdeal_mul_span_le_succ I h (d + 1)))

theorem isIntegralOverIdeal_of_pow_succ_mem_mul_pow (I : Ideal R) (h : R) (d : ℕ)
    (hd : h ^ (d + 1) ∈ I * (I ⊔ Ideal.span {h}) ^ d) : IsIntegralOverIdeal I h := by
  obtain ⟨c, hc, he⟩ := mul_sup_span_pow_le_integralEquationIdeal I h d hd
  exact ⟨d + 1, c, hc, he⟩

end Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation
