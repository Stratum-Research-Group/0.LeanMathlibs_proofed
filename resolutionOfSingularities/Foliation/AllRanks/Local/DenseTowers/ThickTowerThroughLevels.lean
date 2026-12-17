import Foliation.AllRanks.Local.DenseTowers.SplittingStructure
import Foliation.Curves.Local.ThickTowers.CyclicBlockBasics

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem exists_thickTower_through_levels {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : BlockConditionsUpTo F S.tieField S.φ' C m) : ∀ l ≤ m, ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧
      (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField l := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨T, hT, hTh, hL, _⟩ := hH.exists_thickTower
    exact ⟨T, hT, hTh, ⟨T.numBlocks, le_rfl, hL⟩, hL⟩
  | succ l ih =>
    intro hl
    obtain ⟨T, hT, hTh, ⟨j, hj, hjL⟩, hTL⟩ := ih (by omega)
    obtain ⟨_, hblk, hbr, _⟩ := hB l (by omega)
    refine ⟨T.snoc (C.block l), (T.isTower_snoc_iff _ F).2 ⟨hT, hTL ▸ hblk⟩, thick_snoc T _ hTh ?_,
      ⟨j, by simp; omega, by rw [T.L_snoc_of_le _ F j hj]; exact hjL⟩, ?_⟩
    · intro t; rw [hTL]; show breadth _ (C.elem l t) ≠ ⊤; rw [hbr t]; exact EReal.coe_ne_top _
    · rw [BlockTower.snoc_J, T.L_snoc_succ, hTL]; rfl

end

end

end Foliation.AllRanks.Local.DenseTowers
