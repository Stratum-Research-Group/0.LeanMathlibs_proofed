import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StratumMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial; rw [← Units.val_mul, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by unfold unitMonomial; exact Units.ne_zero _

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => simp [unitMonomial_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_sum {r : ℕ} {ι : Type*} (e : Fin r → Kˣ) (s : Finset ι) (f : ι → Fin r → ℤ) :
    unitMonomial e (∑ l ∈ s, f l) = ∏ l ∈ s, unitMonomial e (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitMonomial_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, unitMonomial_add, ih]

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : unitMonomial e (Pi.single j 1) = (e j : K) := by
  classical
  unfold unitMonomial
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero]) (by simp)]
  simp

variable {R S : Subalgebra k K}

theorem isUnitIn_mul {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_one : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_le (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x := ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem isUnitIn_pow {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem isUnitIn_div {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ l ∈ s, IsUnitIn R (f l)) : IsUnitIn R (∏ l ∈ s, f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact isUnitIn_mul (h x (Finset.mem_insert_self _ _)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isUnitIn_div_trans {x y z : K} (h1 : IsUnitIn R (x / y)) (h2 : IsUnitIn R (y / z)) (hy : y ≠ 0) : IsUnitIn R (x / z) := by
  have : x / z = (x / y) * (y / z) := by field_simp
  rw [this]; exact isUnitIn_mul h1 h2

theorem isUnitIn_div_symm {x y : K} (h : IsUnitIn R (x / y)) : IsUnitIn R (y / x) := by
  have := isUnitIn_inv h; rwa [inv_div] at this

theorem isUnitIn_mul_div_mul {x y x' y' : K} (h : IsUnitIn R (x / y)) (h' : IsUnitIn R (x' / y')) : IsUnitIn R ((x * x') / (y * y')) := by
  rw [mul_div_mul_comm]; exact isUnitIn_mul h h'

theorem isUnitIn_pow_div_pow {x y : K} (h : IsUnitIn R (x / y)) (n : ℕ) : IsUnitIn R (x ^ n / y ^ n) := by
  rw [← div_pow]; exact isUnitIn_pow h n

theorem isUnitIn_prod_div_prod {ι : Type*} (s : Finset ι) (f g : ι → K) (h : ∀ l ∈ s, IsUnitIn R (f l / g l)) :
    IsUnitIn R ((∏ l ∈ s, f l) / ∏ l ∈ s, g l) := by
  rw [← Finset.prod_div_distrib]; exact isUnitIn_prod s _ h

theorem isUnitIn_div_of_le (hRS : R ≤ S) {x y : K} (h : IsUnitIn R (x / y)) : IsUnitIn S (x / y) := isUnitIn_of_le hRS h

theorem eq_of_isUnitIn_unitMonomial_div {πR : Set K} (C : LogCoordinates R πR) {b b' : Fin C.r → ℤ} (hb : b ∈ C.Q) (hb' : b' ∈ C.Q)
    (h : IsUnitIn R (unitMonomial C.e b / unitMonomial C.e b')) : b = b' := by
  refine C.inj b hb b' hb' _ h ?_
  show unitMonomial C.e b = unitMonomial C.e b / unitMonomial C.e b' * unitMonomial C.e b'
  rw [div_mul_cancel₀ _ (unitMonomial_ne_zero C.e b')]

theorem eq_sum_toNat_smul_single {n : ℕ} (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) : a = ∑ l, (a l).toNat • Pi.single l 1 := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun l _ hl => by
    rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hl), smul_zero]) (by simp)]
  rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (ha j)]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
