import Mathlib
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
open AddMonoidAlgebra

def consAddEquiv (n : ℕ) : (Fin (n + 1) → ℤ) ≃+ ℤ × (Fin n → ℤ) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by simp
  right_inv p := by simp
  map_add' x y := by ext <;> simp [Fin.tail]

noncomputable def laurentEquiv (R : Type*) [CommRing R] (n : ℕ) :
    AddMonoidAlgebra R (Fin (n + 1) → ℤ) ≃+* LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ)) :=
  ((domCongr R R (consAddEquiv n)).trans (curryAlgEquiv R)).toRingEquiv

theorem isIntegrallyClosed_laurentPolynomial (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (LaurentPolynomial R) :=
  isIntegrallyClosed_of_isLocalization (R := Polynomial R) (LaurentPolynomial R)
    (Submonoid.powers Polynomial.X) (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

theorem isIntegrallyClosed_addMonoidAlgebra_pi_int (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    ∀ n : ℕ, IsIntegrallyClosed (AddMonoidAlgebra R (Fin n → ℤ))
  | 0 => IsIntegrallyClosed.of_equiv (uniqueRingEquiv (R := R) (M := Fin 0 → ℤ)).symm
  | n + 1 => by
    have := isIntegrallyClosed_addMonoidAlgebra_pi_int R n
    have := isIntegrallyClosed_laurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ))
    exact IsIntegrallyClosed.of_equiv (laurentEquiv R n).symm

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
