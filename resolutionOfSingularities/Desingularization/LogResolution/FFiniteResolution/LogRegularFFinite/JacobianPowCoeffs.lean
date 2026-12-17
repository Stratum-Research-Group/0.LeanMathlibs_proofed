import Mathlib
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TaylorCoeffJacobian

open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients

theorem degree_add_degree_of_mem_antidiagonal {D : ℕ} {β : Fin D →₀ ℕ} {x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal β) :
    x.1.degree + x.2.degree = β.degree := by
  rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hx), map_add]

theorem one_le_degree_of_ne_zero {D : ℕ} {β : Fin D →₀ ℕ} (h : β ≠ 0) : 1 ≤ β.degree := by
  rcases Nat.eq_zero_or_pos β.degree with h0 | h0
  · exact absurd ((Finsupp.degree_eq_zero_iff β).1 h0) h
  · exact h0

section
theorem det_mem_and_adjugate_mem {K : Type*} [CommRing K] (A : Subring K) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ a b, M a b ∈ A) : M.det ∈ A ∧ ∀ a b, M.adjugate a b ∈ A := by
  let MA : Matrix n n A := fun a b => ⟨M a b, hM a b⟩
  have h : M = (A.subtype).mapMatrix MA := by ext a b; rfl
  rw [h, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨(Matrix.det MA).2, fun a b => (Matrix.adjugate MA a b).2⟩
end

section
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
variable {σ k : Type*} [CommRing k] (δ : Derivation ℤ k k)

theorem coeff_coeffDeriv (g : MvPolynomial σ k) (d : σ →₀ ℕ) :
    (coeffDeriv δ g).coeff d = δ (g.coeff d) := by
  classical
  simp only [coeffDeriv, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

theorem coeffDeriv_add (g h : MvPolynomial σ k) :
    coeffDeriv δ (g + h) = coeffDeriv δ g + coeffDeriv δ h := by
  ext d; simp [coeff_coeffDeriv]

theorem coeffDeriv_C (c : k) :
    coeffDeriv δ (MvPolynomial.C c : MvPolynomial σ k) = MvPolynomial.C (δ c) := by
  classical
  ext d; rw [coeff_coeffDeriv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]; split_ifs <;> simp

theorem coeffDeriv_mul_X (g : MvPolynomial σ k) (i : σ) :
    coeffDeriv δ (g * MvPolynomial.X i) = coeffDeriv δ g * MvPolynomial.X i := by
  classical
  ext d; rw [coeff_coeffDeriv, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [coeff_coeffDeriv]
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.JacobianPowerCoefficients
