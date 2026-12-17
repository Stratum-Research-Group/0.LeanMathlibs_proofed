import Desingularization.SemistableReduction.SeriesFamilies.CubeGradingIndependence
namespace Desingularization.SemistableReduction.BallFamilies

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.CubeGradingDetermined

universe u

variable (k : Type u) [Field k]

theorem cubeGradingDetermined : CubeGradingDetermined k := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ hq hwt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  have hle : ∀ w, cubePiece i G v σ w ≤ G'.pc w := by
    intro w x hx
    obtain ⟨f, hf, rfl⟩ := (mem_pieceSubmodule i G v).mp hx
    have h := hwt (splitWeight σ w).1 (splitWeight σ w).2 f hf
    rwa [show (fun b => Sum.elim (splitWeight σ w).1 (splitWeight σ w).2 (σ b)) = w from combineWeight_splitWeight σ w] at h
  have heq : ∀ w, G'.pc w = cubePiece i G v σ w := fun w =>
    le_antisymm (le_of_forall_eq_div G'.pc (cubePiece i G v σ) G'.mul G'.indep hle (mul_mem_cubePiece_add i G v σ hv0)
      (inv_mem_cubePiece_neg i G v σ) (exists_eq_div_cubePiece i G v σ hq) w) (hle w)
  have h1 : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e := by
    intro l e
    rw [show (fun b => Sum.elim l e (σ b)) = combineWeight σ l e from rfl, heq, cubePiece_combineWeight]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · apply eff_eq_of_piece_zero_eq_image i G G'
    have h := h1 0 0
    rw [show (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 from
      (combineWeight_eq_zero_iff σ).mpr ⟨rfl, rfl⟩] at h
    rw [h, cubeGradedPiece_zero]
  · apply rk_eq_add_card G σ G'
    intro w
    rw [heq, cubePiece, pieceSubmodule_ne_bot_iff i G v hv0]

theorem existsCubeGrading : ExistsCubeGrading k := by
  intro K K' _ _ _ _ i ι _ v N j G hq
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  let σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm)
  let G' : Desingularization.LogRegularModels.TorusGrading k K' (j + Fintype.card ι) :=
    { pc := cubePiece i G v σ
      one := one_mem_cubePiece_zero i G v σ
      mul := mul_mem_cubePiece_add i G v σ hv0
      inv := inv_mem_cubePiece_neg i G v σ
      indep := (iSupIndep_pieceSubmodule i G v hq).comp (splitWeight_injective σ)
      frac := exists_eq_div_cubePiece i G v σ hq }
  refine ⟨G', σ, fun l e => ?_⟩
  show ((cubePiece i G v σ (combineWeight σ l e)) : Set K') = _
  rw [cubePiece_combineWeight]
  rfl

end Desingularization.SemistableReduction.BallFamilies
