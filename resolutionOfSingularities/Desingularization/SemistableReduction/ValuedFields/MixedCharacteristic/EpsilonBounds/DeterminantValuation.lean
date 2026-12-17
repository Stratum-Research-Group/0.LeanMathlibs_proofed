import Mathlib
open scoped NNReal
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_sign {a : Type*} [Fintype a] [DecidableEq a] (σ : Equiv.Perm a) :
    w ((Equiv.Perm.sign σ : ℤ) : Ω) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

variable {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

theorem valuation_det_one (A : Matrix a b Ω) (e₁ e₂ : a ≃ b) :
    w (A.submatrix id e₁).det = w (A.submatrix id e₂).det := by
  have h : A.submatrix id e₂ =
      (A.submatrix id e₁).submatrix id (e₂.trans e₁.symm : Equiv.Perm a) := by
    ext i j
    simp
  rw [h, Matrix.det_permute', map_mul, valuation_sign, one_mul]

theorem valuation_det_sub (A : Matrix a b Ω) (f : c ≃ a) (g : c ≃ b) (e : a ≃ b) :
    w (A.submatrix f g).det = w (A.submatrix id e).det := by
  have h : A.submatrix f g = (A.submatrix id (f.symm.trans g)).submatrix f f := by
    ext i j
    simp
  rw [h, Matrix.det_submatrix_equiv_self]
  exact valuation_det_one w A _ _

theorem valuation_det_le (A : Matrix a a Ω) (M : ℝ≥0) (h : ∀ i j, w (A i j) ≤ M) :
    w A.det ≤ M ^ Fintype.card a := by
  rw [Matrix.det_apply']
  refine w.map_sum_le fun σ _ => ?_
  rw [map_mul, valuation_sign, one_mul, map_prod]
  calc ∏ i, w (A (σ i) i) ≤ ∏ _i : a, M := Finset.prod_le_prod' fun i _ => h _ _
    _ = M ^ Fintype.card a := by simp

theorem det_mem {O : Type*} [CommRing O] [Algebra O Ω] (R : Subalgebra O Ω) (A : Matrix a a Ω)
    (h : ∀ i j, A i j ∈ R) :
    A.det ∈ R := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem R _) (prod_mem fun i _ => h _ _)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.EpsilonInvariant
