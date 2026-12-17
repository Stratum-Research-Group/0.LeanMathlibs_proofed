import Desingularization.LogResolution.StableChartRefinement.RelationIdealQuotient
import Desingularization.HenselianFunctions.CharpolyRootValuation
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]

open Polynomial in
noncomputable def monicPolynomial (N : ℕ) (a : Fin N → F) : F[X] := X ^ N + ∑ i : Fin N, C (a i) * X ^ (i : ℕ)

open Polynomial in
theorem monicPolynomial_monic (N : ℕ) (a : Fin N → F) : (monicPolynomial N a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

open Polynomial in
theorem monicPolynomial_natDegree (N : ℕ) (a : Fin N → F) : (monicPolynomial N a).natDegree = N := by
  unfold monicPolynomial
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt a

open Polynomial in
theorem monicPolynomial_coeff (N : ℕ) (a : Fin N → F) (j : ℕ) :
    (monicPolynomial N a).coeff j = if h : j < N then a ⟨j, h⟩ else if j = N then 1 else 0 := by
  unfold monicPolynomial
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j < N
  · rw [dif_pos h, if_neg (by omega), zero_add]
    rw [Finset.sum_eq_single ⟨j, h⟩
      (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm))) (by simp)]
    simp
  · rw [dif_neg h]
    have hz : ∑ i : Fin N, (if j = (i : ℕ) then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (by omega)
    rw [hz, add_zero]

open Polynomial in
theorem monicPolynomial_isRoot_iff (N : ℕ) (a : Fin N → F) (z : F) :
    (monicPolynomial N a).IsRoot z ↔ z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 := by
  simp [monicPolynomial, IsRoot, eval_finsetSum]

theorem forall_nnnorm_root_le_iff (N : ℕ) (a : Fin N → F) (θ : ℝ≥0) :
    (∀ z : F, z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 → ‖z‖₊ ≤ θ) ↔ ∀ j : Fin N, ‖a j‖₊ ≤ θ ^ (N - j) := by
  have h := Desingularization.HenselianFunctions.rootValuation_bound_iff_coeff_bound F (NormedField.valuation (K := F)) (monicPolynomial N a) θ (monicPolynomial_monic N a)
  rw [monicPolynomial_natDegree] at h
  simp only [NormedField.valuation_apply, monicPolynomial_isRoot_iff] at h
  rw [h]
  constructor
  · intro H j
    have hj := H (N - j) (by omega)
    rw [monicPolynomial_coeff, dif_pos (by omega)] at hj
    have e : (⟨N - (N - (j : ℕ)), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
    rwa [e] at hj
  · intro H i hi
    rw [monicPolynomial_coeff]
    by_cases hi0 : i = 0
    · subst hi0
      simp
    · rw [dif_pos (by omega)]
      have hh := H ⟨N - i, by omega⟩
      simpa [show N - (N - i) = i by omega] using hh

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
