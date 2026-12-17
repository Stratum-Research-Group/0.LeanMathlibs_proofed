import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial

universe u

variable {Λ : Type u} [CommRing Λ]

theorem coeff_coeffDerivative {σ : Type*} (D : Derivation ℤ Λ Λ) (g : MvPolynomial σ Λ) (n : σ →₀ ℕ) :
    coeff n (coeffDerivative D g) = D (coeff n g) := by
  classical
  unfold coeffDerivative
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

noncomputable def coeffDerivation {σ : Type*} (D : Derivation ℤ Λ Λ) : Derivation ℤ (MvPolynomial σ Λ) (MvPolynomial σ Λ) where
  toFun := coeffDerivative D
  map_add' f g := by ext n; simp only [coeff_coeffDerivative, MvPolynomial.coeff_add_apply, map_add]
  map_smul' z f := by ext n; simp only [coeff_coeffDerivative, AddMonoidAlgebra.coeff_smul_apply, map_zsmul, RingHom.id_apply]
  map_one_eq_zero' := by
    ext n
    classical
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_coeffDerivative, MvPolynomial.coeff_zero_apply]
    rw [coeff_one]
    split_ifs <;> simp
  leibniz' f g := by
    classical
    ext n
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_coeffDerivative, smul_eq_mul, MvPolynomial.coeff_add_apply, coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    exact (Finsupp.sum_antidiagonal_swap n (fun a b : σ →₀ ℕ => coeff a g * D (coeff b f))).symm

theorem coeffDerivation_apply {σ : Type*} (D : Derivation ℤ Λ Λ) (g : MvPolynomial σ Λ) : coeffDerivation D g = coeffDerivative D g := rfl

theorem coeffDerivative_C {σ : Type*} (D : Derivation ℤ Λ Λ) (a : Λ) : coeffDerivative (σ := σ) D (C a) = C (D a) := by
  classical
  ext n
  rw [coeff_coeffDerivative, coeff_C, coeff_C]
  split_ifs <;> simp

theorem coeffDerivative_X {σ : Type*} (D : Derivation ℤ Λ Λ) (j : σ) : coeffDerivative D (X j : MvPolynomial σ Λ) = 0 := by
  classical
  ext n
  rw [coeff_coeffDerivative, coeff_X, MvPolynomial.coeff_zero_apply]
  split_ifs <;> simp

noncomputable def derivativeRowDerivation {n N : ℕ} (D : Fin n → Derivation ℤ Λ Λ) :
    Fin (n + N) → Derivation ℤ (MvPolynomial (Fin N) Λ) (MvPolynomial (Fin N) Λ) :=
  Fin.append (fun i => coeffDerivation (D i)) (fun j => (pderiv j).restrictScalars ℤ)

theorem derivativeRowDerivation_apply {n N : ℕ} (D : Fin n → Derivation ℤ Λ Λ) (i : Fin (n + N)) (g : MvPolynomial (Fin N) Λ) :
    derivativeRowDerivation D i g = derivativeRow D g i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [derivativeRowDerivation, derivativeRow, Fin.append_left, coeffDerivation_apply]
  · simp [derivativeRowDerivation, derivativeRow, Fin.append_right]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
