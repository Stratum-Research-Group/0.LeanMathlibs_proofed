import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeGradedPieceIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem cubeGradingDetermined : CubeGradingDetermined vk := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ hq hwt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  have hle : ∀ w, gradedPieceOfWeight i G v σ w ≤ G'.pc w := by
    intro w x hx
    obtain ⟨f, hf, rfl⟩ := (mem_gradedPieceSubmodule i G v).mp hx
    have h := hwt (splitWeight σ w).1 (splitWeight σ w).2 f hf
    rwa [show (fun b => Sum.elim (splitWeight σ w).1 (splitWeight σ w).2 (σ b)) = w from joinWeight_splitWeight σ w] at h
  have heq : ∀ w, G'.pc w = gradedPieceOfWeight i G v σ w := fun w =>
    le_antisymm (le_of_exists_eq_div G'.pc (gradedPieceOfWeight i G v σ) G'.mul G'.indep hle (mul_mem_gradedPieceOfWeight i G v σ hv0)
      (inv_mem_gradedPieceOfWeight i G v σ) (gradedPieceOfWeight_exists_eq_div i G v σ hq) w) (hle w)
  have h1 : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e := by
    intro l e
    rw [show (fun b => Sum.elim l e (σ b)) = joinWeight σ l e from rfl, heq, gradedPieceOfWeight_joinWeight]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · apply degreeZeroTrdeg_eq_of_component_zero_eq_image i G G'
    have h := h1 0 0
    rw [show (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 from
      (joinWeight_eq_zero_iff σ).mpr ⟨rfl, rfl⟩] at h
    rw [h, cubeGradedPiece_zero]
  · apply rank_eq_add_card G σ G'
    intro w
    rw [heq, gradedPieceOfWeight, gradedPieceSubmodule_ne_bot_iff i G v hv0]

theorem existsCubeGrading : ExistsCubeGrading vk := by
  intro K K' _ _ _ _ i ι _ v N j G hq
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  let σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm)
  let G' : TorusGrading vk K' (j + Fintype.card ι) :=
    { pc := gradedPieceOfWeight i G v σ
      one := one_mem_gradedPieceOfWeight i G v σ
      mul := mul_mem_gradedPieceOfWeight i G v σ hv0
      inv := inv_mem_gradedPieceOfWeight i G v σ
      indep := (iSupIndep_gradedPieceSubmodule i G v hq).comp (splitWeight_injective σ)
      frac := gradedPieceOfWeight_exists_eq_div i G v σ hq }
  refine ⟨G', σ, fun l e => ?_⟩
  show ((gradedPieceOfWeight i G v σ (joinWeight σ l e)) : Set K') = _
  rw [gradedPieceOfWeight_joinWeight]
  rfl
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
