import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.Integrality
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.DirectionGrading
universe u

section

open AddMonoidAlgebra

variable {K : Type u} [Field K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirectionMonoidHom (D : Fin r) : Multiplicative (Fin r → ℤ) →* LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) where
  toFun m := LaurentPolynomial.C (single m.toAdd (1 : K)) * LaurentPolynomial.T (m.toAdd D)
  map_one' := by
    simp only [toAdd_one, Pi.zero_apply, LaurentPolynomial.T_zero, mul_one]
    rw [← one_def, map_one]
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, LaurentPolynomial.T_add]
    rw [← mul_one (1 : K), ← single_mul_single, map_mul]
    ring

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →ₐ[K] LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  AddMonoidAlgebra.lift K (LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Fin r → ℤ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirectionMonoidHom D)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection_single (D : Fin r) (n : Fin r → ℤ) (c : K) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection D (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = LaurentPolynomial.C (single n c) * LaurentPolynomial.T (n D) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection, AddMonoidAlgebra.lift_single]
  show c • (LaurentPolynomial.C (single n (1 : K)) * LaurentPolynomial.T (n D)) = _
  rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, ← mul_assoc, ← map_mul]
  congr 2
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, single_mul_single, zero_add, mul_one]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_C_mul_T (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m j : ℤ) :
    (LaurentPolynomial.C s * LaurentPolynomial.T m).coeff j = if m = j then s else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, coeff_single, Finsupp.single_apply]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_gradingAlongDirection (D : Fin r) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (j : ℤ) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection D y).coeff j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D j y := by
  classical
  conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component y]
  conv_rhs => rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_component y]
  rw [map_sum, coeff_sum, Finsupp.finsetSum_apply, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.gradingAlongDirection_single, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_C_mul_T, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_homogeneous D j (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n _)]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_mul_T (f : LaurentPolynomial (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (M j : ℤ) :
    (f * LaurentPolynomial.T M).coeff j = f.coeff (j - M) := by
  rw [LaurentPolynomial.T, coeff_mul_single_apply, mul_one, sub_eq_add_neg]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.coeff_toLaurent_natCast {S : Type*} [Semiring S] (f : Polynomial S) (n : ℕ) :
    (Polynomial.toLaurent f).coeff (n : ℤ) = f.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_polynomial_shift {S : Type*} [Semiring S] (f : LaurentPolynomial S) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ g : Polynomial S, Polynomial.toLaurent g = f * LaurentPolynomial.T m := by
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  refine ⟨n, fun m hm => ⟨g * Polynomial.X ^ (m - n), ?_⟩⟩
  rw [map_mul, hg, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_assoc,
    ← LaurentPolynomial.T_add]
  congr 2
  push_cast [hm]; ring

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.DirectionGrading
