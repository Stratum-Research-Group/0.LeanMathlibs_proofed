import Mathlib

open PowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_add_lt_one {a b : P} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_lt_one (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_sum_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → P) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (h1 : ‖f i₀‖ = 1) (h : ∀ i ∈ s, i ≠ i₀ → ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ = 1 := by
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : ‖∑ i ∈ s.erase i₀, f i‖ < 1 :=
    norm_sum_lt_one _ _ fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hlt.ne'), h1]
  exact max_eq_left hlt.le

def HasIntegralCoeffs (x : PowerSeries P) : Prop := ∀ n, ‖coeff n x‖ ≤ 1

def IsCloseCoeffwise (x y : PowerSeries P) : Prop := ∀ n, ‖coeff n (x - y)‖ < 1

def LowCoeffsNormLtOne (M : ℕ) (x : PowerSeries P) : Prop := ∀ n, n < M → ‖coeff n x‖ < 1

lemma HasIntegralCoeffs.mul {x y : PowerSeries P} (hx : HasIntegralCoeffs x) (hy : HasIntegralCoeffs y) : HasIntegralCoeffs (x * y) := fun n => by
  rw [coeff_mul]
  refine norm_sum_le_one _ _ fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hx _) (norm_nonneg _) (hy _)

lemma hasIntegralCoeffs_powerSeries_one : HasIntegralCoeffs (1 : PowerSeries P) := fun n => by
  rw [coeff_one]
  split_ifs <;> simp

lemma hasIntegralCoeffs_C_of_norm_le_one {a : P} (ha : ‖a‖ ≤ 1) : HasIntegralCoeffs (C a : PowerSeries P) := fun n => by
  rw [coeff_C]
  split_ifs <;> simp [ha]

lemma HasIntegralCoeffs.pow {x : PowerSeries P} (hx : HasIntegralCoeffs x) (n : ℕ) : HasIntegralCoeffs (x ^ n) := by
  induction n with
  | zero => simpa using hasIntegralCoeffs_powerSeries_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

lemma isCloseCoeffwise_refl (x : PowerSeries P) : IsCloseCoeffwise x x := fun n => by simp

lemma IsCloseCoeffwise.symm {x y : PowerSeries P} (h : IsCloseCoeffwise x y) : IsCloseCoeffwise y x := fun n => by
  rw [← neg_sub, map_neg, norm_neg]
  exact h n

lemma IsCloseCoeffwise.trans {x y z : PowerSeries P} (h1 : IsCloseCoeffwise x y) (h2 : IsCloseCoeffwise y z) : IsCloseCoeffwise x z := fun n => by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e, map_add]
  exact norm_add_lt_one (h1 n) (h2 n)

lemma IsCloseCoeffwise.add {x y x' y' : PowerSeries P} (h1 : IsCloseCoeffwise x x') (h2 : IsCloseCoeffwise y y') : IsCloseCoeffwise (x + y) (x' + y') :=
  fun n => by
  have e : x + y - (x' + y') = (x - x') + (y - y') := by ring
  rw [e, map_add]
  exact norm_add_lt_one (h1 n) (h2 n)

lemma isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs {x y : PowerSeries P} (hx : IsCloseCoeffwise x 0) (hy : HasIntegralCoeffs y) : IsCloseCoeffwise (x * y) 0 := fun n => by
  rw [sub_zero, coeff_mul]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [norm_mul]
  have h0 := hx i.1
  rw [sub_zero] at h0
  calc ‖coeff i.1 x‖ * ‖coeff i.2 y‖ ≤ ‖coeff i.1 x‖ * 1 :=
        mul_le_mul_of_nonneg_left (hy _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h0

end Desingularization.NilpotentDerivations.OrderIdeals
