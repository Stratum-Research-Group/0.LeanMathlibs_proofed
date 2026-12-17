import Foliation.Curves.Local.ThickTowers.TowerTruncation
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerCyclicBridge

open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem blockConditionsUpTo_mono {F : MonomialFrame K} {L : IntermediateField k Ω} {φ' : ℝ} {C : CyclicBlockData Ω} {m m' : ℕ}
    (h : m' ≤ m) (hS : BlockConditionsUpTo F L φ' C m) : BlockConditionsUpTo F L φ' C m' := fun l hl => hS l (by omega)

theorem splittingStructureUpTo_mono {F : MonomialFrame K} {S : CyclicBlockSetting K} {C : CyclicBlockData Ω} {m m' : ℕ} (h : m' ≤ m)
    (hS : SplittingStructureUpTo K F S C m) : SplittingStructureUpTo K F S C m' :=
  ⟨blockConditionsUpTo_mono h hS.1, fun l hl => hS.2 l (by omega)⟩

theorem exists_thickTower_extending_lev (F : MonomialFrame K) (T : BlockTower Ω) (hT : T.IsBlockTower F) (hTh : T.IsThick F)
    (φ' : ℝ) (C : CyclicBlockData Ω) :
    ∀ m, BlockConditionsUpTo F (T.stageField F T.numBlocks) φ' C m → ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧
      T'.numBlocks = T.numBlocks + m ∧ (∀ j ≤ T.numBlocks, T'.stageField F j = T.stageField F j) ∧
      ∀ l ≤ m, T'.stageField F (T.numBlocks + l) = C.levelField (T.stageField F T.numBlocks) l
  | 0, _ => ⟨T, hT, hTh, rfl, fun _ _ => rfl, fun l hl => by
      obtain rfl : l = 0 := by omega
      rfl⟩
  | m + 1, hS => by
    obtain ⟨T', hT', hTh', hJ, hlow, hlev⟩ :=
      exists_thickTower_extending_lev F T hT hTh φ' C m (blockConditionsUpTo_mono (by omega) hS)
    obtain ⟨_, hblk, hB1, -⟩ := hS m (by omega)
    have htop : T'.stageField F T'.numBlocks = C.levelField (T.stageField F T.numBlocks) m := by rw [hJ]; exact hlev m le_rfl
    refine ⟨T'.snoc (C.block m), ?_, ?_, ?_, ?_, ?_⟩
    · exact (T'.isTower_snoc_iff (C.block m) F).2 ⟨hT', by rw [htop]; exact hblk⟩
    · refine BlockTower.thick_snoc F T' (C.block m) hTh' fun t => ?_
      rw [htop]
      show breadth _ (C.elem m t) ≠ ⊤
      rw [hB1 t]; exact EReal.coe_ne_top _
    · show T'.numBlocks + 1 = T.numBlocks + (m + 1); omega
    · intro j hj; rw [T'.L_snoc_of_le (C.block m) F j (by omega), hlow j hj]
    · intro l hl
      rcases Nat.lt_or_ge l (m + 1) with h | h
      · rw [T'.L_snoc_of_le (C.block m) F (T.numBlocks + l) (by omega), hlev l (by omega)]
      · obtain rfl : l = m + 1 := by omega
        rw [show T.numBlocks + (m + 1) = T'.numBlocks + 1 by omega, T'.L_snoc_succ (C.block m) F, htop]
        rfl

theorem exists_thickTower_containing_lev {F : MonomialFrame K} {S : CyclicBlockSetting K} (hS : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsUpTo F S.tieField S.φ' C m) : ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧
      ∃ j0 : ℕ, j0 + m = T'.numBlocks ∧ ∀ l ≤ m, T'.stageField F (j0 + l) = C.levelField S.tieField l := by
  obtain ⟨T, hT, hTh, htop, -⟩ := hS.exists_thickTower
  rw [← htop] at hSB
  obtain ⟨T', hT', hTh', hJ, -, hlev⟩ := exists_thickTower_extending_lev F T hT hTh S.φ' C m hSB
  exact ⟨T', hT', hTh', T.numBlocks, hJ.symm, fun l hl => by rw [hlev l hl, htop]⟩

theorem isThickTowerPair_lev {F : MonomialFrame K} {S : CyclicBlockSetting K} (hS : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsUpTo F S.tieField S.φ' C m) {l l' : ℕ} (h : l ≤ l') (hl' : l' ≤ m) :
    IsThickTowerPair F (C.levelField S.tieField l) (C.levelField S.tieField l') := by
  obtain ⟨T', hT', hTh', j0, hJ, hlev⟩ := exists_thickTower_containing_lev hS hSB
  exact ⟨T', hT', hTh', j0 + l, j0 + l', by omega, by omega, hlev l (by omega), hlev l' hl'⟩

theorem isMember_lev {F : MonomialFrame K} {S : CyclicBlockSetting K} (hS : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hSB : BlockConditionsUpTo F S.tieField S.φ' C m) {l : ℕ} (hl : l ≤ m) : IsThickTowerMember F (C.levelField S.tieField l) := by
  obtain ⟨T', hT', hTh', j0, hJ, hlev⟩ := exists_thickTower_containing_lev hS hSB
  exact ⟨T', hT', hTh', j0 + l, by omega, hlev l hl⟩

theorem AdaptedTowerData.exists_thickTower_top_eq_tie {F : MonomialFrame K} {D : Derivation k Ω Ω} (A : AdaptedTowerData F D) :
    ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ T.stageField F T.numBlocks = A.toCyclicBlockSetting.tieField ∧ ∀ j t, T.generator j t ∈ K := by
  refine ⟨A.tower.trunc A.tieLength A.tieLength_le, BlockTower.trunc_isTower F A.tower A.tieLength A.tieLength_le A.maxThick.1,
    BlockTower.trunc_thick F A.tower A.tieLength A.tieLength_le A.maxThick.2.1, ?_, fun j t => A.tie_mem_baseField ⟨Fin.castLE A.tieLength_le j, t⟩ j.2⟩
  exact BlockTower.trunc_L F A.tower A.tieLength A.tieLength_le A.tieLength le_rfl

end Foliation.AllRanks.Local.DenseTowers
