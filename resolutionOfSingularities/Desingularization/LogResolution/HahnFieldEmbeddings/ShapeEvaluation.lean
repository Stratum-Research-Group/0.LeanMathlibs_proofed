import Desingularization.LogResolution.HahnFieldEmbeddings.GoodPoints
import Desingularization.HahnEmbedding.FiberGroupAction
open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def applyLetter (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (t : ((I × Bool) × Fin M) ⊕ Bool) :
    Desingularization.AbsorbingWords.PointClassOver k κ v :=
  match t with
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem applyLetter_inl (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (l : I × Bool) (j : Fin M) :
    applyLetter R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem applyLetter_inr (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (b : Bool) :
    applyLetter R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (applyLetter R α s y x) := rfl

theorem evalShape_nil (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : S.evalShape R [] α s y = y := rfl

theorem isLegalShape_of_isLegalShape_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (applyLetter R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem move_false_eq_toFun_neg (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (a : Fin N → κ) (ha : S.IsLegal y a) :
    S.mv (i₀, false) a y = R.rho (-(a j₀)) y := by
  set y' := R.rho (-(a j₀)) y
  have hxi : S.xi y' = S.xi y := R.rho_xi _ _
  have ha' : S.IsLegal y' a := ha.of_index_eq hxi
  have h1 : S.mv (i₀, true) a y' = y := by
    rw [R.rho_mv y' a ha', ← R.rho_add, add_neg_cancel, R.rho_zero]
  have h2 := S.mv_inv i₀ true a y' ha'
  rw [h1] at h2
  exact h2

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup
