import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.IntegralAwayMap

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

noncomputable abbrev univariateGrading (n : ℕ) : Submodule R (MvPolynomial Unit K) :=
  (MvPolynomial.homogeneousSubmodule Unit K n).restrictScalars R

attribute [local instance] MvPolynomial.gradedAlgebra in
noncomputable instance instGradedAlgebraUnivariateGrading : GradedAlgebra (univariateGrading R K) :=
  { (MvPolynomial.gradedAlgebra : GradedAlgebra (MvPolynomial.homogeneousSubmodule Unit K)) with }

variable {R K}

noncomputable abbrev evalOne : MvPolynomial Unit K →+* K := MvPolynomial.eval fun _ => 1

theorem eq_C_evalOne_mul_X_pow {n : ℕ} {b : MvPolynomial Unit K} (hb : b ∈ univariateGrading R K n) :
    b = MvPolynomial.C (evalOne b) * MvPolynomial.X () ^ n := by
  classical
  have hb' : b.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hb
  have key : b = MvPolynomial.C (b.coeff (Finsupp.single () n)) * MvPolynomial.X () ^ n := by
    ext e
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases he : Finsupp.single () n = e
    · subst he; simp
    · rw [if_neg he, mul_zero]
      by_contra hne
      have hw := hb' hne
      apply he
      ext
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw.symm
  conv_rhs => rw [key]
  simpa using key

theorem eq_zero_of_evalOne_eq_zero {n : ℕ} {b : MvPolynomial Unit K} (hb : b ∈ univariateGrading R K n) (h : evalOne b = 0) :
    b = 0 := by
  rw [eq_C_evalOne_mul_X_pow hb, h, map_zero, zero_mul]

theorem isIntegral_of_equation_of_isIntegral_coeff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {y : B} {k : ℕ}
    {c : ℕ → B} (hc : ∀ j, IsIntegral A (c j))
    (h : y ^ k + ∑ j ∈ Finset.range k, c j * y ^ j = 0) : IsIntegral A y := by
  classical
  let I := integralClosure A B
  let q : Polynomial I := Polynomial.X ^ k +
    ∑ j ∈ Finset.range k, Polynomial.C (⟨c j, hc j⟩ : I) * Polynomial.X ^ j
  have hdeg : (∑ j ∈ Finset.range k, Polynomial.C (⟨c j, hc j⟩ : I) * Polynomial.X ^ j).degree <
      (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun j hj => ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  have hI : IsIntegral I y := by
    refine ⟨q, Polynomial.monic_X_pow_add hdeg, ?_⟩
    simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact h
  exact isIntegral_trans (R := A) (A := I) y hI

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
