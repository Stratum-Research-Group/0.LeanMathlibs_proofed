import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PointCorrespondence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def coeffSubring (R : Subalgebra k K) (σ : Type) : Subring (MvPolynomial σ K) where
  carrier := {P | ∀ d, P.coeff d ∈ R}
  mul_mem' := by
    classical
    intro P Q hP hQ d
    rw [MvPolynomial.coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => R.mul_mem (hP x.1) (hQ x.2)
  one_mem' := by
    classical
    intro d
    rw [MvPolynomial.coeff_one]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := by
    classical
    intro P Q hP hQ d
    rw [MvPolynomial.coeff_add_apply]
    exact R.add_mem (hP d) (hQ d)
  zero_mem' := by
    classical
    intro d
    rw [MvPolynomial.coeff_zero_apply]
    exact R.zero_mem
  neg_mem' := by
    classical
    intro P hP d
    rw [MvPolynomial.coeff_neg]
    exact R.neg_mem (hP d)

theorem C_mem_coeffSubring {R : Subalgebra k K} {σ : Type} {c : K} (hc : c ∈ R) : MvPolynomial.C c ∈ coeffSubring R σ := by
  classical
  intro d
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

theorem X_mem_coeffSubring (R : Subalgebra k K) {σ : Type} (b : σ) : MvPolynomial.X b ∈ coeffSubring R σ := by
  classical
  intro d
  rw [MvPolynomial.coeff_X']
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem coeff_mul_mem {R : Subalgebra k K} {M : Submodule R K} {σ : Type} {P Q : MvPolynomial σ K}
    (hP : ∀ d, P.coeff d ∈ M) (hQ : Q ∈ coeffSubring R σ) : ∀ d, (P * Q).coeff d ∈ M := by
  classical
  intro d
  rw [MvPolynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x _ => ?_
  have h := M.smul_mem (⟨Q.coeff x.2, hQ x.2⟩ : R) (hP x.1)
  rw [mul_comm]
  exact h

theorem coeff_C_mem_of_mem {R : Subalgebra k K} {M : Submodule R K} {σ : Type} {c : K} (hc : c ∈ M) :
    ∀ d, (MvPolynomial.C c : MvPolynomial σ K).coeff d ∈ M := by
  classical
  intro d
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact M.zero_mem

theorem coeff_aeval_mem {R : Subalgebra k K} {M : Submodule R K} {σ τ : Type} {P : MvPolynomial σ K}
    (Z : σ → MvPolynomial τ K) (hP : ∀ d, P.coeff d ∈ M) (hZ : ∀ j, Z j ∈ coeffSubring R τ) :
    ∀ d, (MvPolynomial.aeval Z P).coeff d ∈ M := by
  classical
  intro d
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.coeff_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.algebraMap_eq]
  exact coeff_mul_mem (coeff_C_mem_of_mem (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hZ i) _) d

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction
