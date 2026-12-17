import Mathlib
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]

def monomial (x : ι → A) (a : ι → ℕ) : A := ∏ i, x i ^ a i

variable (x : ι → A)

theorem monomial_add (a b : ι → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

theorem monomial_single (t : ι) : monomial x (Pi.single t 1) = x t := by
  unfold monomial
  rw [Finset.prod_eq_single t]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem sub_single_add_single {a : ι → ℕ} {t : ι} (h : a t ≠ 0) : a - Pi.single t 1 + Pi.single t 1 = a := by
  funext i
  by_cases hi : i = t
  · subst hi
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_apply, hi]

theorem monomial_eq_mul_monomial_sub_single {a : ι → ℕ} {t : ι} (h : a t ≠ 0) : monomial x a = x t * monomial x (a - Pi.single t 1) := by
  conv_lhs => rw [← sub_single_add_single h]
  rw [monomial_add, monomial_single, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
