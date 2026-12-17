import Mathlib

set_option linter.style.longLine false

namespace Foliation.AllRanks.Local.Slicing

section

open Polynomial

section AlgOver

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] (φ : R →+* K)

def IsAlgebraicVia (x : K) : Prop := ∃ Pol : R[X], Pol ≠ 0 ∧ (Pol.map φ).eval x = 0

variable {φ}

theorem isAlgebraicVia_iff (x : K) : IsAlgebraicVia φ x ↔ @IsAlgebraic R K _ _ φ.toAlgebra x := by
  letI := φ.toAlgebra
  constructor
  · rintro ⟨Pol, hP, he⟩
    exact ⟨Pol, hP, by rw [aeval_def, ← eval_map]; exact he⟩
  · rintro ⟨Pol, hP, he⟩
    exact ⟨Pol, hP, by rw [aeval_def, ← eval_map] at he; exact he⟩

theorem isAlgebraicVia_add {x y : K} (hx : IsAlgebraicVia φ x) (hy : IsAlgebraicVia φ y) : IsAlgebraicVia φ (x + y) := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff] at *; exact hx.add hy

theorem isAlgebraicVia_mul {x y : K} (hx : IsAlgebraicVia φ x) (hy : IsAlgebraicVia φ y) : IsAlgebraicVia φ (x * y) := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff] at *; exact hx.mul hy

theorem isAlgebraicVia_sub {x y : K} (hx : IsAlgebraicVia φ x) (hy : IsAlgebraicVia φ y) : IsAlgebraicVia φ (x - y) := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff] at *; exact hx.sub hy

theorem isAlgebraicVia_inv {x : K} (hx : IsAlgebraicVia φ x) : IsAlgebraicVia φ x⁻¹ := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff] at *; exact hx.inv

theorem isAlgebraicVia_div {x y : K} (hx : IsAlgebraicVia φ x) (hy : IsAlgebraicVia φ y) : IsAlgebraicVia φ (x / y) := by
  rw [div_eq_mul_inv]; exact isAlgebraicVia_mul hx (isAlgebraicVia_inv hy)

theorem isAlgebraicVia_pow {x : K} (hx : IsAlgebraicVia φ x) (n : ℕ) : IsAlgebraicVia φ (x ^ n) := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff] at *; exact hx.pow n

theorem isAlgebraicVia_zpow {x : K} (hx : IsAlgebraicVia φ x) (n : ℤ) : IsAlgebraicVia φ (x ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isAlgebraicVia_pow hx n
  · rw [zpow_negSucc]; exact isAlgebraicVia_inv (isAlgebraicVia_pow hx _)

theorem isAlgebraicVia_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsAlgebraicVia φ (f i)) :
    IsAlgebraicVia φ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨X - 1, X_sub_C_ne_zero 1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isAlgebraicVia_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isAlgebraicVia_of_mul_eq (a b : R) (hb : b ≠ 0) (x : K) (hx : φ a = φ b * x) : IsAlgebraicVia φ x := by
  refine ⟨C b * X - C a, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, if_false, sub_zero,
      coeff_zero] at this
    exact hb this
  · simp [hx]

theorem isAlgebraicVia_of_isRoot (q : K[X]) (hq : q ≠ 0) (hc : ∀ i, IsAlgebraicVia φ (q.coeff i)) (x : K) (hx : q.eval x = 0) :
    IsAlgebraicVia φ x := by
  letI := φ.toAlgebra
  rw [isAlgebraicVia_iff]
  set S := Subalgebra.algebraicClosure R K
  have hcS : ∀ i, q.coeff i ∈ S := fun i => (Subalgebra.mem_algebraicClosure R K).mpr ((isAlgebraicVia_iff _).mp (hc i))
  obtain ⟨qS, hqS⟩ : ∃ qS : S[X], qS.map (algebraMap S K) = q := by
    refine ⟨∑ i ∈ q.support, monomial i ⟨q.coeff i, hcS i⟩, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [q.as_sum_support]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_monomial]; rfl
  have hqS0 : qS ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hqS; exact hq hqS.symm
  have halg : IsAlgebraic S x := ⟨qS, hqS0, by rw [aeval_def, ← eval_map, hqS]; exact hx⟩
  exact halg.restrictScalars R

end AlgOver

end

end Foliation.AllRanks.Local.Slicing
