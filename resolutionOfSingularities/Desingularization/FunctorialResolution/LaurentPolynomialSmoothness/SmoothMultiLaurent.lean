import Desingularization.SemistableReduction.LogChartAlgebra.IntegrallyClosedLaurentPolynomial
import Desingularization.Statements
universe u

namespace Desingularization.FunctorialResolution.LaurentPolynomialSmoothness

open AddMonoidAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras

theorem smooth_self (R : Type u) [CommRing R] : Algebra.Smooth R R := by
  infer_instance

theorem smooth_multiLaurent_pi (R : Type u) [CommRing R] : ∀ n : ℕ, Algebra.Smooth R (AddMonoidAlgebra R (Fin n → ℤ)) := by
  intro n
  induction n with
  | zero =>
    have := smooth_self R
    exact Algebra.Smooth.of_equiv (AddMonoidAlgebra.uniqueAlgEquiv R (Fin 0 → ℤ)).symm
  | succ n ih =>
    have hA : Algebra.Smooth (AddMonoidAlgebra R (Fin n → ℤ))
        (LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ))) := by
      have h1 : Algebra.Smooth (AddMonoidAlgebra R (Fin n → ℤ))
          (Polynomial (AddMonoidAlgebra R (Fin n → ℤ))) := ⟨inferInstance, inferInstance⟩
      have h3 : IsScalarTower (AddMonoidAlgebra R (Fin n → ℤ))
          (Polynomial (AddMonoidAlgebra R (Fin n → ℤ)))
          (LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ))) := by
        refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r => ?_)
        simp [LaurentPolynomial.algebraMap_eq_toLaurent]
      have h2 : Algebra.Smooth (Polynomial (AddMonoidAlgebra R (Fin n → ℤ)))
          (LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ))) :=
        Algebra.Smooth.of_isLocalization_Away Polynomial.X
      exact Algebra.Smooth.comp _ (Polynomial (AddMonoidAlgebra R (Fin n → ℤ))) _
    have hR : Algebra.Smooth R (LaurentPolynomial (AddMonoidAlgebra R (Fin n → ℤ))) :=
      Algebra.Smooth.comp R (AddMonoidAlgebra R (Fin n → ℤ)) _
    exact Algebra.Smooth.of_equiv
      ((AddMonoidAlgebra.domCongr R R (consAddEquiv n)).trans (AddMonoidAlgebra.curryAlgEquiv R)).symm

noncomputable def finsuppEquivPi (n : ℕ) : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
  (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv

theorem smooth_multiLaurent (R : Type u) [CommRing R] (n : ℕ) : Algebra.Smooth R (AddMonoidAlgebra R (Fin n →₀ ℤ)) := by
  have := smooth_multiLaurent_pi R n
  exact Algebra.Smooth.of_equiv (AddMonoidAlgebra.domCongr R R (finsuppEquivPi n)).symm

theorem isDomain_multiLaurent (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) : IsDomain (AddMonoidAlgebra R (Fin n →₀ ℤ)) := by
  infer_instance

end Desingularization.FunctorialResolution.LaurentPolynomialSmoothness
