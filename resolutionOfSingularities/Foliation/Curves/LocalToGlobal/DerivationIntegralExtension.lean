import Foliation.Curves.LocalToGlobal.KummerCoverHypothesesAndInertia

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_apply_mem_of_isIntegral [CharZero k] (K L : IntermediateField k E) (hKL : K ≤ L) (D : Derivation k E E)
    (hD : ∀ h ∈ K, D h ∈ K) {y : E} (hy : y ∈ L) (hint : IsIntegral K y) : D y ∈ L := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hP : ∀ p : K[X], D (aeval y p) - aeval y (derivative p) * D y ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : D (aeval y (p + q)) - aeval y (derivative (p + q)) * D y =
          (D (aeval y p) - aeval y (derivative p) * D y) + (D (aeval y q) - aeval y (derivative q) * D y) := by
        rw [_root_.map_add, _root_.map_add, derivative_add, _root_.map_add]; ring
      rw [e]; exact L.add_mem hp hq
    | monomial n a =>
      have e : D (aeval y (monomial n a)) - aeval y (derivative (monomial n a)) * D y =
          y ^ n * D (algebraMap K E a) := by
        rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          _root_.map_mul, _root_.map_natCast, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [e]
      exact L.mul_mem (pow_mem hy n) (hKL (hD _ a.2))
  have hf := hP (minpoly K y)
  rw [minpoly.aeval, _root_.map_zero, zero_sub, neg_mem_iff] at hf
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have hne : aeval y (derivative (minpoly K y)) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K y)
  have hdL : aeval y (derivative (minpoly K y)) ∈ L := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact L.mul_mem (hKL ((derivative (minpoly K y)).coeff i).2) (pow_mem hy i)
  have : D y = (aeval y (derivative (minpoly K y)) * D y) / aeval y (derivative (minpoly K y)) := by
    field_simp
  rw [this]; exact L.div_mem hf hdL

end Foliation.Curves.LocalToGlobal
