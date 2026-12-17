import Mathlib
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints

theorem isSeparable_of_aeval_derivative_ne_zero {F L : Type*} [Field F] [Field L] [Algebra F L] {x : L} (g : F[X])
    (hg : aeval x g = 0) (hg' : aeval x (derivative g) ≠ 0) : IsSeparable F x := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg'
  have hint : IsIntegral F x := (IsAlgebraic.isIntegral ⟨g, hg0, hg⟩)
  obtain ⟨h, rfl⟩ := minpoly.dvd F x hg
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hg'
  have hm' : derivative (minpoly F x) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hg'
    exact hg' rfl
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hm'

theorem derivative_aeval_option_elim {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {σ : Type*}
    (w : σ → S) (q : MvPolynomial (Option σ) R) :
    derivative (MvPolynomial.aeval (fun o => Option.elim o (X : S[X]) fun i => C (w i)) q) =
      MvPolynomial.aeval (fun o => Option.elim o (X : S[X]) fun i => C (w i))
        (MvPolynomial.pderiv none q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.pderiv_C, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, derivative_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, derivative_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    cases i with
    | none => simp [MvPolynomial.pderiv_X_self]
    | some j => simp [MvPolynomial.pderiv_X_of_ne (show (some j : Option σ) ≠ none by simp)]

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
