import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowDivByMonomial
noncomputable section
open Module
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
variable {A : Type u} [CommRing A] {N : ℕ}

def coeffSlice (j : Fin N) (β : Fin N →₀ ℕ) : MvPolynomial (Fin N) A →ₗ[A] Polynomial A :=
  (MvPolynomial.basisMonomials (Fin N) A).constr A
    (fun m => if m.erase j = β then Polynomial.monomial (m j) (1 : A) else 0)

theorem coeffSlice_monomial (j : Fin N) (β m : Fin N →₀ ℕ) (c : A) :
    coeffSlice j β (MvPolynomial.monomial m c) = if m.erase j = β then Polynomial.monomial (m j) c else 0 := by
  have h : MvPolynomial.monomial m c = c • (MvPolynomial.basisMonomials (Fin N) A) m := by
    simp [MvPolynomial.smul_monomial]
  rw [h, map_smul, coeffSlice, Basis.constr_basis]
  split_ifs
  · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
  · rw [smul_zero]

theorem erase_single_add (j : Fin N) (n : ℕ) (m : Fin N →₀ ℕ) : (Finsupp.single j n + m).erase j = m.erase j := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Finsupp.erase_ne hi]

theorem coeffSlice_aeval_X_mul (j : Fin N) (β : Fin N →₀ ℕ) (P : Polynomial A) (h : MvPolynomial (Fin N) A) :
    coeffSlice j β (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin N) A) P * h) = P * coeffSlice j β h := by
  induction h using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial m c =>
    induction P using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
    | monomial n c' =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_pow_eq_monomial,
        MvPolynomial.monomial_mul, coeffSlice_monomial, coeffSlice_monomial, erase_single_add,
        Finsupp.add_apply, Finsupp.single_eq_same]
      split_ifs
      · rw [Polynomial.monomial_mul_monomial]
      · rw [mul_zero]

theorem coeffSlice_erase_coeff (j : Fin N) (m : Fin N →₀ ℕ) (h : MvPolynomial (Fin N) A) :
    (coeffSlice j (m.erase j) h).coeff (m j) = h.coeff m := by
  induction h using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, MvPolynomial.coeff_add_apply]
  | monomial m' c =>
    rw [coeffSlice_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : m' = m
    · subst hm; simp
    · rw [if_neg hm]
      split_ifs with h1
      · rw [Polynomial.coeff_monomial_apply, if_neg]
        intro h2
        apply hm
        ext i
        by_cases hi : i = j
        · rw [hi, h2]
        · have h3 := DFunLike.congr_fun h1 i
          rwa [Finsupp.erase_ne hi, Finsupp.erase_ne hi] at h3
      · simp

theorem mcCoyTheoremUnitCoeff : McCoyTheoremUnitCoeff.{u} := by
  intro A _ N j P h m hu h0
  have h1 : P * coeffSlice j (m.erase j) h = 0 := by rw [← coeffSlice_aeval_X_mul, h0, map_zero]
  have h2 : coeffSlice j (m.erase j) h ∈ nonZeroDivisors (Polynomial A) :=
    Polynomial.mem_nonzeroDivisors_of_coeff_mem (m j) (by rw [coeffSlice_erase_coeff]; exact hu.mem_nonZeroDivisors)
  exact h2.2 P h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
