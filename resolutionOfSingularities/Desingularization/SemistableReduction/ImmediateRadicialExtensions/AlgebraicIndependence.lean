import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

theorem coeff_zero_eq_zero_of_aeval_eq_zero {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K)
    (I : Ideal A) {n : ℕ} (a : Fin n → A) {W : K} (hWA : W ∈ A)
    (hWI : ∀ x : A, (⟨W * x, A.mul_mem hWA x.2⟩ : A) ∈ I)
    (hu : AlgebraicIndependent k (fun i => Ideal.Quotient.mk I (a i)))
    (Q : Polynomial (Algebra.adjoin k (Set.range fun i => (a i : K))))
    (hQ : Polynomial.aeval W Q = 0) : Q.coeff 0 = 0 := by
  have hBA : Algebra.adjoin k (Set.range fun i => (a i : K)) ≤ A := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (a i).2
  have hr : Polynomial.aeval W Q.divX ∈ A := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact A.mul_mem (hBA (Q.divX.coeff j).2) (A.pow_mem hWA _)
  have hsplit : Polynomial.aeval W Q = Polynomial.aeval W Q.divX * W + (Q.coeff 0 : K) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q]
    simp
  have hc : (Q.coeff 0 : K) = W * (-(Polynomial.aeval W Q.divX)) := by
    rw [hQ] at hsplit
    linear_combination -hsplit
  have hcB : (Q.coeff 0 : K) ∈ (MvPolynomial.aeval (R := k) (fun i => (a i : K))).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact (Q.coeff 0).2
  obtain ⟨P, hP⟩ := hcB
  have hPA : (MvPolynomial.aeval (R := k) a P : K) =
      MvPolynomial.aeval (R := k) (fun i => (a i : K)) P := by
    rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hmem : MvPolynomial.aeval (R := k) a P ∈ I := by
    have hx : -(Polynomial.aeval W Q.divX) ∈ A := A.neg_mem hr
    convert hWI ⟨_, hx⟩ using 1
    apply Subtype.ext
    rw [hPA]
    exact hP.trans hc
  have hP0 : P = 0 := by
    have h1 : MvPolynomial.aeval (R := k) (fun i => Ideal.Quotient.mk I (a i)) P = 0 := by
      have : MvPolynomial.aeval (R := k) (fun i => Ideal.Quotient.mk I (a i)) P
          = Ideal.Quotient.mkₐ k I (MvPolynomial.aeval (R := k) a P) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rfl
      rw [this, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    exact hu (by rw [h1, map_zero])
  apply Subtype.ext
  rw [← hP, hP0, map_zero]
  rfl

theorem algebraicIndependent_option_of_mul_mem_ideal {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K)
    (I : Ideal A) {n : ℕ} (a : Fin n → A) {W : K} (hWA : W ∈ A) (hW0 : W ≠ 0)
    (hWI : ∀ x : A, (⟨W * x, A.mul_mem hWA x.2⟩ : A) ∈ I)
    (hu : AlgebraicIndependent k (fun i => Ideal.Quotient.mk I (a i))) :
    AlgebraicIndependent k (fun o : Option (Fin n) => o.elim W fun i => (a i : K)) := by
  have hx : AlgebraicIndependent k (fun i => (a i : K)) := by
    have h1 : AlgebraicIndependent k a :=
      AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k I) hu
    exact h1.map' (f := A.val) Subtype.val_injective
  refine AlgebraicIndependent.option_iff.mpr ⟨hx, ?_⟩
  rintro ⟨Q, hQ0, hQ⟩
  apply hQ0
  have key : ∀ j, ∀ Q : Polynomial (Algebra.adjoin k (Set.range fun i => (a i : K))),
      Polynomial.aeval W Q = 0 → Q.coeff j = 0 := by
    intro j
    induction j with
    | zero => exact fun Q hQ => coeff_zero_eq_zero_of_aeval_eq_zero A I a hWA hWI hu Q hQ
    | succ j ih =>
      intro Q hQ
      have h0 := coeff_zero_eq_zero_of_aeval_eq_zero A I a hWA hWI hu Q hQ
      have hsplit : Polynomial.aeval W Q = Polynomial.aeval W Q.divX * W := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add Q]
        simp [h0]
      rw [← Polynomial.coeff_divX]
      apply ih
      rw [hQ] at hsplit
      exact (mul_eq_zero.mp hsplit.symm).resolve_right hW0
  apply Polynomial.ext
  intro j
  rw [key j Q hQ, Polynomial.coeff_zero]

end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
