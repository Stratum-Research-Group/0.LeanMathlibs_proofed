import Mathlib

namespace Foliation.Curves.GlobalStep
open Finset

theorem withTopInt_natCast_eq_intCast (n : ℕ) : ((n : ℕ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) := (WithTop.coe_natCast n).symm

theorem withTopInt_sub_natCast_le_iff (x : WithTop ℤ) (c : ℤ) (d : ℕ) :
    ((c - d : ℤ) : WithTop ℤ) ≤ x ↔ (c : WithTop ℤ) ≤ x + ((d : ℕ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [withTopInt_natCast_eq_intCast, ← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem withTopInt_sub_natCast_lt_iff (x : WithTop ℤ) (c : ℤ) (d : ℕ) :
    ((c - d : ℤ) : WithTop ℤ) < x ↔ (c : WithTop ℤ) < x + ((d : ℕ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => exact iff_of_true (WithTop.coe_lt_top _) (by simp)
  | coe m =>
    rw [withTopInt_natCast_eq_intCast, ← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe]; omega

theorem withTopInt_sub_natCast_eq_iff (x : WithTop ℤ) (c : ℤ) (d : ℕ) :
    ((c - d : ℤ) : WithTop ℤ) = x ↔ (c : WithTop ℤ) = x + ((d : ℕ) : WithTop ℤ) := by
  induction x using WithTop.recTopCoe with
  | top => exact iff_of_false (WithTop.coe_ne_top) (by simp)
  | coe m =>
    rw [withTopInt_natCast_eq_intCast, ← WithTop.coe_add, WithTop.coe_inj, WithTop.coe_inj]; omega

theorem withTopInt_coe_add_lt_add (a b : ℤ) (p q : WithTop ℤ) (hp : (a : WithTop ℤ) < p) (hq : (b : WithTop ℤ) ≤ q) :
    ((a + b : ℤ) : WithTop ℤ) < p + q := by
  induction p using WithTop.recTopCoe with
  | top => simp
  | coe p =>
    induction q using WithTop.recTopCoe with
    | top => simp
    | coe q =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      rw [WithTop.coe_lt_coe] at hp; rw [WithTop.coe_le_coe] at hq; omega

theorem withTopInt_coe_add_le_add (a b : ℤ) (p q : WithTop ℤ) (hp : (a : WithTop ℤ) ≤ p) (hq : (b : WithTop ℤ) ≤ q) :
    ((a + b : ℤ) : WithTop ℤ) ≤ p + q := by
  rw [WithTop.coe_add]; exact add_le_add hp hq

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]

theorem derivation_iterate_mul_eq_sum_antidiagonal (δ : Derivation k A A) (n : ℕ) (a b : A) :
    (⇑δ)^[n] (a * b) = ∑ ij ∈ HasAntidiagonal.antidiagonal n, n.choose ij.1 • ((⇑δ)^[ij.1] a * (⇑δ)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm]
    exact congrArg _ (mul_comm _ _)

end Foliation.Curves.GlobalStep
