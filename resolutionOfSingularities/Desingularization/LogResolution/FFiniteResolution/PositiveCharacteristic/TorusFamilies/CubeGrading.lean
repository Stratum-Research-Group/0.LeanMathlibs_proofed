import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeGradingRank
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGradingCharacterization
universe u
variable (k : Type u) [Field k]

theorem cubeGradingCharacterization : CubeGradingCharacterization k := by
  intro K K' _ _ _ _ i ι _ v N j j' G G' σ hq hwt
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  have hle : ∀ w, weightPiece i G v σ w ≤ G'.pc w := by
    intro w x hx
    obtain ⟨f, hf, rfl⟩ := (mem_cubeSubmodule i G v).mp hx
    have h := hwt (splitWeight σ w).1 (splitWeight σ w).2 f hf
    rwa [show (fun b => Sum.elim (splitWeight σ w).1 (splitWeight σ w).2 (σ b)) = w from combineWeight_splitWeight σ w] at h
  have heq : ∀ w, G'.pc w = weightPiece i G v σ w := fun w =>
    le_antisymm (le_of_exists_eq_div G'.pc (weightPiece i G v σ) G'.mul G'.indep hle (mul_mem_weightPiece i G v σ hv0)
      (inv_mem_weightPiece i G v σ) (exists_eq_div_iSup_weightPiece i G v σ hq) w) (hle w)
  have h1 : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e := by
    intro l e
    rw [show (fun b => Sum.elim l e (σ b)) = combineWeight σ l e from rfl, heq, weightPiece_combineWeight]
    rfl
  refine ⟨h1, ?_, ?_⟩
  · apply effectiveDimension_eq i G G'
    have h := h1 0 0
    rw [show (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 from
      (combineWeight_eq_zero_iff σ).mpr ⟨rfl, rfl⟩] at h
    rw [h, cubeGradedPiece_zero]
  · apply rank_eq_add_card G σ G'
    intro w
    rw [heq, weightPiece, cubeSubmodule_ne_bot_iff i G v hv0]

theorem cubeGradingExists : CubeGradingExists k := by
  intro K K' _ _ _ _ i ι _ v N j G hq
  have hv0 : ∀ a, v a ≠ 0 := fun a => hq.2.1.ne_zero a
  let σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin ι).symm)
  let G' : TorusGrading k K' (j + Fintype.card ι) :=
    { pc := weightPiece i G v σ
      one := one_mem_weightPiece i G v σ
      mul := mul_mem_weightPiece i G v σ hv0
      inv := inv_mem_weightPiece i G v σ
      indep := (iSupIndep_cubeSubmodule i G v hq).comp (splitWeight_injective σ)
      frac := exists_eq_div_iSup_weightPiece i G v σ hq }
  refine ⟨G', σ, fun l e => ?_⟩
  show ((weightPiece i G v σ (combineWeight σ l e)) : Set K') = _
  rw [weightPiece_combineWeight]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
