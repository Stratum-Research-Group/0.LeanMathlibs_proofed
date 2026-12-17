import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ClearedCoefficients
open scoped BigOperators
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
universe u

section
variable {R : Type*} [CommRing R]

noncomputable def weightedPowerSum (c : ℕ → R) (Z : R) (n : ℕ) : R := ∑ j ∈ Finset.range n, c (j + 1) * Z ^ j

noncomputable def monicRelation (c : ℕ → R) (n : ℕ) : R[X] :=
  X ^ n - ∑ j ∈ Finset.range n, C (c (j + 1) * (-c 0) ^ j) * X ^ (n - 1 - j)

theorem mul_weightedPowerSum_eq_neg_of_sum_eq_zero (c : ℕ → R) (Z : R) (n : ℕ) (h : ∑ j ∈ Finset.range (n + 1), c j * Z ^ j = 0) :
    Z * weightedPowerSum c Z n = -c 0 := by
  rw [Finset.sum_range_succ'] at h
  rw [weightedPowerSum, Finset.mul_sum]
  have hs : ∑ j ∈ Finset.range n, Z * (c (j + 1) * Z ^ j) =
      ∑ j ∈ Finset.range n, c (j + 1) * Z ^ (j + 1) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp only [pow_zero, mul_one] at h
  linear_combination h

theorem degree_sum_C_mul_X_pow_lt (c : ℕ → R) (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, C (c (j + 1) * (-c 0) ^ j) * X ^ (n - 1 - j) : R[X]).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem monicRelation_monic (c : ℕ → R) (n : ℕ) (hn : 1 ≤ n) [Nontrivial R] : (monicRelation c n).Monic :=
  monic_X_pow_sub (degree_sum_C_mul_X_pow_lt c n hn)

theorem monicRelation_eval_weightedPowerSum (c : ℕ → R) (Z : R) (n : ℕ) (hn : 1 ≤ n) (hZY : Z * weightedPowerSum c Z n = -c 0) :
    (monicRelation c n).eval (weightedPowerSum c Z n) = 0 := by
  have hY : weightedPowerSum c Z n = ∑ j ∈ Finset.range n, c (j + 1) * Z ^ j := rfl
  set Y := weightedPowerSum c Z n with hYdef
  clear_value Y
  rw [monicRelation, eval_sub, eval_pow, eval_X, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have key : ∑ j ∈ Finset.range n, c (j + 1) * (-c 0) ^ j * Y ^ (n - 1 - j) =
      Y ^ (n - 1) * ∑ j ∈ Finset.range n, c (j + 1) * Z ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← hZY, mul_pow]
    have hp : Y ^ (n - 1) = Y ^ j * Y ^ (n - 1 - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp]
    ring
  rw [key, ← hY, ← pow_succ, Nat.sub_add_cancel hn, sub_self]

theorem coeff_monicRelation_mem {A : Type*} [CommRing A] [Algebra A R] (B : Subalgebra A R) (c : ℕ → R) (n : ℕ)
    (hc : ∀ j, c j ∈ B) (i : ℕ) : (monicRelation c n).coeff i ∈ B := by
  rw [monicRelation, coeff_sub, coeff_X_pow, finsetSum_coeff]
  refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun j _ => ?_)
  · split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact Subalgebra.mul_mem _ (hc _) (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (hc 0)) _)
    · exact Subalgebra.zero_mem _

end

section
variable {R : Type*} [CommRing R] {F : Type*} [CommRing F]

theorem map_weightedPowerSum (φ : R →+* F) (c : ℕ → R) (Z : R) (n : ℕ) (hn : 1 ≤ n) (h1 : φ (c 1) = 1) (hZ : φ Z = 0) :
    φ (weightedPowerSum c Z n) = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [weightedPowerSum, map_sum, Finset.sum_range_succ']
  simp [hZ, h1]

theorem map_monicRelation (φ : R →+* F) (c : ℕ → R) (n' : ℕ) (h0 : φ (c 0) = 0) (h1 : φ (c 1) = 1) :
    (monicRelation c (n' + 1)).map φ = X ^ (n' + 1) - X ^ n' := by
  rw [monicRelation, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_sum, Finset.sum_range_succ']
  simp [h0, h1]

theorem map_derivative_monicRelation_eval_eq_one (φ : R →+* F) (c : ℕ → R) (Z : R) (n : ℕ) (hn : 1 ≤ n) (h0 : φ (c 0) = 0)
    (h1 : φ (c 1) = 1) (hZ : φ Z = 0) : φ ((derivative (monicRelation c n)).eval (weightedPowerSum c Z n)) = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, map_monicRelation φ c n' h0 h1,
    map_weightedPowerSum φ c Z _ hn h1 hZ]
  rw [derivative_sub, derivative_X_pow, derivative_X_pow]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  push_cast
  rcases n' with _ | n'
  · simp
  · push_cast
    ring

theorem weightedPowerSum_sub (c : ℕ → R) (Z : R) (n : ℕ) (hn : 1 ≤ n) :
    weightedPowerSum c Z n - c 1 = ∑ j ∈ Finset.range (n - 1), c (j + 2) * Z ^ (j + 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [weightedPowerSum, Finset.sum_range_succ']
  simp

end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
