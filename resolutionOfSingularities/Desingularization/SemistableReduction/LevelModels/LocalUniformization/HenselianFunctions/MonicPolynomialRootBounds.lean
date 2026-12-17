import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RelationIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CharpolyRootBounds
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]

open Polynomial in
noncomputable def monicOfCoeffs (N : ℕ) (a : Fin N → F) : F[X] := X ^ N + ∑ i : Fin N, C (a i) * X ^ (i : ℕ)

open Polynomial in
theorem monicOfCoeffs_monic (N : ℕ) (a : Fin N → F) : (monicOfCoeffs N a).Monic :=
  monic_X_pow_add (degree_sum_fin_lt a)

open Polynomial in
theorem monicOfCoeffs_natDegree (N : ℕ) (a : Fin N → F) : (monicOfCoeffs N a).natDegree = N := by
  unfold monicOfCoeffs
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]; exact degree_sum_fin_lt a

open Polynomial in
theorem monicOfCoeffs_coeff (N : ℕ) (a : Fin N → F) (j : ℕ) :
    (monicOfCoeffs N a).coeff j = if h : j < N then a ⟨j, h⟩ else if j = N then 1 else 0 := by
  unfold monicOfCoeffs
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : j < N
  · rw [dif_pos h, if_neg (by omega), zero_add]
    rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm))) (by simp)]
    simp
  · rw [dif_neg h]
    have hs : ∑ i : Fin N, (if j = (i : ℕ) then a i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (by omega)
    rw [hs, add_zero]

open Polynomial in
theorem monicOfCoeffs_isRoot_iff (N : ℕ) (a : Fin N → F) (z : F) :
    (monicOfCoeffs N a).IsRoot z ↔ z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 := by
  simp [monicOfCoeffs, IsRoot, eval_finsetSum]

theorem roots_nnnorm_le_iff_coeff_nnnorm_le_pow (N : ℕ) (a : Fin N → F) (θ : ℝ≥0) :
    (∀ z : F, z ^ N + ∑ i : Fin N, a i * z ^ (i : ℕ) = 0 → ‖z‖₊ ≤ θ) ↔ ∀ j : Fin N, ‖a j‖₊ ≤ θ ^ (N - j) := by
  have h := rootBoundIffCoeffBound F (NormedField.valuation (K := F)) (monicOfCoeffs N a) θ (monicOfCoeffs_monic N a)
  rw [monicOfCoeffs_natDegree] at h
  simp only [NormedField.valuation_apply, monicOfCoeffs_isRoot_iff] at h
  rw [h]
  constructor
  · intro H j
    have hj := H (N - j) (by omega)
    rw [monicOfCoeffs_coeff, dif_pos (by omega)] at hj
    have e : (⟨N - (N - (j : ℕ)), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
    rwa [e] at hj
  · intro H i hi
    rw [monicOfCoeffs_coeff]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [dif_pos (by omega)]
      have hk := H ⟨N - i, by omega⟩
      simpa [show N - (N - i) = i by omega] using hk

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
