import Mathlib
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPowerSeries

variable {σ L : Type*} [Field L]

def orderIdeal (σ L : Type*) [Field L] (D : ℕ) : Ideal (MvPowerSeries σ L) where
  carrier := {f | ∀ I : σ →₀ ℕ, I.degree ≤ D → coeff I f = 0}
  add_mem' := fun {f g} hf hg I hI => by rw [map_add, hf I hI, hg I hI, add_zero]
  zero_mem' := fun I _ => map_zero _
  smul_mem' := fun c f hf I hI => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero (fun ab hab => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have : ab.2.degree ≤ D := by
      have := congrArg Finsupp.degree hab
      rw [map_add] at this; omega
    rw [hf _ this, mul_zero]

theorem orderIdeal_antitone {D D' : ℕ} (h : D ≤ D') : orderIdeal σ L D' ≤ orderIdeal σ L D :=
  fun _ hf I hI => hf I (hI.trans h)

theorem orderIdeal_sq (D : ℕ) : orderIdeal σ L D ^ 2 ≤ orderIdeal σ L (D + 1) := by
  classical
  rw [sq, Ideal.mul_le]
  intro f hf g hg I hI
  rw [coeff_mul]
  refine Finset.sum_eq_zero (fun ab hab => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 := congrArg Finsupp.degree hab
  rw [map_add] at h1
  by_cases h2 : ab.1.degree ≤ D
  · rw [hf _ h2, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem eq_zero_of_forall_mem_orderIdeal {f : MvPowerSeries σ L} (h : ∀ D, f ∈ orderIdeal σ L D) : f = 0 := by
  ext I
  exact h I.degree I le_rfl

def IsBounded (v : Valuation L ℝ≥0) (W : ℕ → ℝ≥0) (D : ℕ) (f : MvPowerSeries σ L) : Prop :=
  ∀ I : σ →₀ ℕ, I.degree ≤ D → v (coeff I f) ≤ W I.degree

structure IsMultiplicativeWeight (W : ℕ → ℝ≥0) (D : ℕ) : Prop where
  zero : 1 ≤ W 0
  one : 1 ≤ W 1
  mul : ∀ a b, a + b ≤ D → W a * W b ≤ W (a + b)

variable {v : Valuation L ℝ≥0} {W : ℕ → ℝ≥0} {D : ℕ}

theorem IsBounded.add {f g : MvPowerSeries σ L} (hf : IsBounded v W D f) (hg : IsBounded v W D g) : IsBounded v W D (f + g) :=
  fun I hI => by rw [map_add]; exact v.map_add_le (hf I hI) (hg I hI)

theorem IsBounded.mul (hW : IsMultiplicativeWeight W D) {f g : MvPowerSeries σ L} (hf : IsBounded v W D f) (hg : IsBounded v W D g) :
    IsBounded v W D (f * g) := fun I hI => by
  classical
  rw [coeff_mul]
  refine v.map_sum_le (fun ab hab => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 := congrArg Finsupp.degree hab
  rw [map_add] at h1
  rw [map_mul, ← h1]
  exact (mul_le_mul' (hf _ (by omega)) (hg _ (by omega))).trans (hW.mul _ _ (by omega))

theorem bounded_C (hW : IsMultiplicativeWeight W D) {c : L} (hc : v c ≤ 1) : IsBounded v W D (C c : MvPowerSeries σ L) :=
  fun I _ => by
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [h, map_zero]; exact hc.trans hW.zero
  · rw [map_zero]; exact zero_le

theorem bounded_X (hW : IsMultiplicativeWeight W D) (i : σ) : IsBounded v W D (X i : MvPowerSeries σ L) := fun I _ => by
  classical
  rw [coeff_X]
  split_ifs with h
  · rw [h, Finsupp.degree_single, map_one]; exact hW.one
  · rw [map_zero]; exact zero_le

noncomputable def weight (E : ℝ≥0) (a : ℕ) : ℝ≥0 := if a = 0 then 1 else E ^ (4 * a - 3)

noncomputable def weightAtZero (E : ℝ≥0) (D a : ℕ) : ℝ≥0 := if a = D then E ^ (4 * D - 6) else weight E a

theorem weight_zero {E : ℝ≥0} (hE : 1 ≤ E) {D : ℕ} (hD : 2 ≤ D) : IsMultiplicativeWeight (weightAtZero E D) D where
  zero := by rw [weightAtZero, if_neg (by omega)]; simp [weight]
  one := by rw [weightAtZero, if_neg (by omega)]; simpa [weight] using hE
  mul := fun a b hab => by
    by_cases ha : a = 0
    · have : weightAtZero E D 0 = 1 := by rw [weightAtZero, if_neg (by omega)]; simp [weight]
      rw [ha, this, one_mul, zero_add]
    by_cases hb : b = 0
    · have : weightAtZero E D 0 = 1 := by rw [weightAtZero, if_neg (by omega)]; simp [weight]
      rw [hb, this, mul_one, add_zero]
    rw [weightAtZero, weightAtZero, if_neg (by omega), if_neg (by omega), weight, weight, if_neg ha, if_neg hb, ← pow_add]
    by_cases h : a + b = D
    · rw [weightAtZero, if_pos h]; exact pow_le_pow_right₀ hE (by omega)
    · rw [weightAtZero, if_neg h, weight, if_neg (by omega)]; exact pow_le_pow_right₀ hE (by omega)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
