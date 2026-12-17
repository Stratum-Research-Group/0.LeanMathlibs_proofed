import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.BlockDeterminants

open Matrix

theorem isUnit_det_of_rows_single_of_block_scalar {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (p : ι → Prop) [DecidablePred p] (x : R) (hx : IsUnit x)
    (h1 : ∀ i, ¬ p i → ∀ j, M i j = if j = i then 1 else 0)
    (h2 : ∀ i j, p i → p j → M i j = if i = j then x else 0) : IsUnit M.det := by
  rw [Matrix.twoBlockTriangular_det M p (fun i hi j hj => by
    rw [h1 i hi j, if_neg]; rintro rfl; exact hi hj)]
  have e1 : toSquareBlockProp M p = x • (1 : Matrix _ _ R) := by
    ext i j
    rw [toSquareBlockProp_def, of_apply, h2 i j i.2 j.2, Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun e => h (Subtype.ext e)), if_neg h, smul_zero]
  have e2 : toSquareBlockProp M (fun i => ¬ p i) = 1 := by
    ext i j
    rw [toSquareBlockProp_def, of_apply, h1 i i.2 j, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun e => h (Subtype.ext e.symm)), if_neg h]
  rw [e1, e2, Matrix.det_smul, Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  exact hx.pow _

section
variable {m nB : ℕ} (n : Fin m → ℕ) (hn : ∀ a, n a = nB)

def sigmaFinEquivProdOfConst : (Σ a : Fin m, Fin (n a)) ≃ Fin m × Fin nB :=
  Equiv.sigmaEquivProdOfEquiv (fun a => finCongr (hn a))

theorem sigmaFinEquivProdOfConst_apply (j : Σ a : Fin m, Fin (n a)) : sigmaFinEquivProdOfConst n hn j = (j.1, Fin.cast (hn j.1) j.2) := rfl

theorem sigmaFinEquivProdOfConst_symm_apply (q : Fin m × Fin nB) :
    (sigmaFinEquivProdOfConst n hn).symm q = ⟨q.1, Fin.cast (hn q.1).symm q.2⟩ := rfl

def swapBlocks (a0 a : Fin m) : (Σ a : Fin m, Fin (n a)) ≃ (Σ a : Fin m, Fin (n a)) :=
  (sigmaFinEquivProdOfConst n hn).trans ((Equiv.prodCongr (Equiv.swap a0 a) (Equiv.refl _)).trans (sigmaFinEquivProdOfConst n hn).symm)

theorem swapBlocks_apply_fst (a0 a : Fin m) (j : Σ a : Fin m, Fin (n a)) :
    (swapBlocks n hn a0 a j).1 = Equiv.swap a0 a j.1 := rfl

theorem swapBlocks_apply_mk_left (a0 a : Fin m) (c : Fin nB) :
    swapBlocks n hn a0 a ⟨a0, Fin.cast (hn a0).symm c⟩ = ⟨a, Fin.cast (hn a).symm c⟩ := by
  simp only [swapBlocks, Equiv.trans_apply, sigmaFinEquivProdOfConst_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.swap_apply_left, Equiv.refl_apply, sigmaFinEquivProdOfConst_symm_apply, Fin.cast_cast, Fin.cast_eq_self]

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.BlockMatrices.BlockDeterminants
