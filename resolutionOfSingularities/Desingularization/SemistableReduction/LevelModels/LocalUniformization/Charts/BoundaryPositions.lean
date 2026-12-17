import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CoordinatesWithTheta
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {F : Type u} [Field F] {r : ℕ} {β : Type} [Fintype β] [DecidableEq β]

def boundaryPositions (r : ℕ) (β : Type) : Fin (r + 1) → Unit ⊕ (Fin r ⊕ β) := Fin.cons (.inl ()) fun l => .inr (.inl l)

theorem monomialFactorDeriv_boundaryPositions_inl (a : Fin (r + 1) → ℕ) : monomialFactorDeriv (F := F) (boundaryPositions r β) a (.inl ()) = a 0 := by
  simp [monomialFactorDeriv, boundaryPositions, Fin.sum_univ_succ]

theorem monomialFactorDeriv_boundaryPositions_inr_inl (a : Fin (r + 1) → ℕ) (l : Fin r) : monomialFactorDeriv (F := F) (boundaryPositions r β) a (.inr (.inl l)) = a l.succ := by
  simp [monomialFactorDeriv, boundaryPositions, Fin.sum_univ_succ]

theorem monomialFactorDeriv_boundaryPositions_inr_inr (a : Fin (r + 1) → ℕ) (b : β) : monomialFactorDeriv (F := F) (boundaryPositions r β) a (.inr (.inr b)) = 0 := by
  simp [monomialFactorDeriv, boundaryPositions, Fin.sum_univ_succ]

theorem det_fromBlocks_one_eq_det_sub {n : Type} [Fintype n] [DecidableEq n] (B c : n → F) (D : Matrix n n F) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit F) (Matrix.of fun _ j => B j) (Matrix.of fun i _ => c i) D).det =
      (Matrix.of fun i j => D i j - c i * B j).det := by
  rw [Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

theorem eq_mul_one_add_of_prod_eq (A A' e0 : F) (px el : Fin r → F) (hpx : ∀ l, px l ≠ 0)
    (h1 : A' * ∏ l, px l * (1 + el l) = A * ∏ l, px l) (h2 : (1 + e0) * ∏ l, (1 + el l) = 1) :
    A' = A * (1 + e0) := by
  have hP : ∏ l, px l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hpx l
  rw [Finset.prod_mul_distrib] at h1
  have h3 : A' * ∏ l, (1 + el l) = A := by
    apply mul_right_cancel₀ hP
    rw [← h1]
    ring
  calc A' = A' * ((1 + e0) * ∏ l, (1 + el l)) := by rw [h2, mul_one]
    _ = (A' * ∏ l, (1 + el l)) * (1 + e0) := by ring
    _ = A * (1 + e0) := by rw [h3]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
