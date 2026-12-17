import Foliation.AllRanks.Local.TerminalTower.Statements
import Foliation.AllRanks.Local.TerminalTower.CyclicBlockStatements
import Foliation.Curves.Local.ThickTowers.CyclicBlockConstruction
import Foliation.Curves.Local.ThickTowers.FixedSplittingStandingFacts

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def BlockConditions {K : IntermediateField k Ω} (_F : MonomialFrame K) (L : IntermediateField k Ω) (C : CyclicBlockData Ω) (m : ℕ) : Prop :=
  ∀ l < m,
    IsBreadthBlock K (C.level L l) (C.blockFamily l) ∧
    (∀ t : Fin (C.blockSize l), breadth (C.level L l) (C.elem l t) = ((C.β l : ℝ) : EReal)) ∧
    IsValuationOrthogonal (C.level L l) (fun t : Fin (C.blockSize l) => boundedDifferential (C.level L l) (C.elem l t)) ∧
    (∀ t : Fin (C.blockSize l), differentialVal (C.level L l) (boundedDifferential (C.level L l) (C.elem l t)) = ((C.β l : ℝ) : EReal)) ∧
    0 < C.μ l ∧ 0 < C.ε l

theorem blockConditions_mono {F : MonomialFrame K} {L : IntermediateField k Ω} {C : CyclicBlockData Ω} {m m' : ℕ}
    (h : m' ≤ m) (hS : BlockConditions F L C m) : BlockConditions F L C m' := fun l hl => hS l (by omega)

theorem level_succ_eq_relAlgClosureAdjoin (C : CyclicBlockData Ω) (L : IntermediateField k Ω) (l : ℕ) :
    C.level L (l + 1) = relAlgClosureAdjoin (C.level L l) (Set.range (C.blockFamily l)) := rfl

def withCoeff (C : CyclicBlockData Ω) (c : ℕ → ℕ → ℕ → Ω) : CyclicBlockData Ω := ⟨C.blockSize, C.elem, C.β, c, C.μ, C.ε⟩

theorem level_withCoeff (C : CyclicBlockData Ω) (c : ℕ → ℕ → ℕ → Ω) (L : IntermediateField k Ω) :
    ∀ l, (withCoeff C c).level L l = C.level L l
  | 0 => rfl
  | l + 1 => by rw [level_succ_eq_relAlgClosureAdjoin, level_succ_eq_relAlgClosureAdjoin, level_withCoeff C c L l]; rfl

def emptyTower : BlockTower Ω := ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩

theorem emptyTower_isTower (F : MonomialFrame K) : (emptyTower (Ω := Ω)).IsBlockTower F := fun j => Fin.elim0 j

theorem emptyTower_thick (F : MonomialFrame K) : (emptyTower (Ω := Ω)).IsThick F := fun p => Fin.elim0 p.1

theorem emptyTower_L (F : MonomialFrame K) : (emptyTower (Ω := Ω)).stageField F (emptyTower (Ω := Ω)).numBlocks = frameFieldAlgClosure F := rfl

theorem emptyTower_J : (emptyTower (Ω := Ω)).numBlocks = 0 := rfl

theorem emptyTower_frameFieldAlgClosure (F : MonomialFrame K) : (emptyTower (Ω := Ω)).stageField F 0 = frameFieldAlgClosure F := rfl

theorem exists_thickTower_of_blockConditions (F : MonomialFrame K) (T : BlockTower Ω) (hT : T.IsBlockTower F) (hTh : T.IsThick F)
    (C : CyclicBlockData Ω) :
    ∀ m, BlockConditions F (T.stageField F T.numBlocks) C m → ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧
      T'.numBlocks = T.numBlocks + m ∧ (∀ j ≤ T.numBlocks, T'.stageField F j = T.stageField F j) ∧
      ∀ l ≤ m, T'.stageField F (T.numBlocks + l) = C.level (T.stageField F T.numBlocks) l
  | 0, _ => ⟨T, hT, hTh, rfl, fun _ _ => rfl, fun l hl => by
      obtain rfl : l = 0 := by omega
      rfl⟩
  | m + 1, hS => by
    obtain ⟨T', hT', hTh', hJ, hlow, hlev⟩ :=
      exists_thickTower_of_blockConditions F T hT hTh C m (blockConditions_mono (by omega) hS)
    obtain ⟨hblk, hB1, -⟩ := hS m (by omega)
    have htop : T'.stageField F T'.numBlocks = C.level (T.stageField F T.numBlocks) m := by rw [hJ]; exact hlev m le_rfl
    refine ⟨T'.snoc (C.blockFamily m), ?_, ?_, ?_, ?_, ?_⟩
    · exact (T'.isTower_snoc_iff (C.blockFamily m) F).2 ⟨hT', by rw [htop]; exact hblk⟩
    · refine BlockTower.thick_snoc F T' (C.blockFamily m) hTh' fun t => ?_
      rw [htop]
      show breadth _ (C.elem m t) ≠ ⊤
      rw [hB1 t]; exact EReal.coe_ne_top _
    · show T'.numBlocks + 1 = T.numBlocks + (m + 1); omega
    · intro j hj; rw [T'.L_snoc_of_le (C.blockFamily m) F j (by omega), hlow j hj]
    · intro l hl
      rcases Nat.lt_or_ge l (m + 1) with h | h
      · rw [T'.L_snoc_of_le (C.blockFamily m) F (T.numBlocks + l) (by omega), hlev l (by omega)]
      · obtain rfl : l = m + 1 := by omega
        rw [show T.numBlocks + (m + 1) = T'.numBlocks + 1 by omega, T'.L_snoc_succ (C.blockFamily m) F, htop]
        rfl

theorem levels_eq_thickTower_of_blockConditions {F : MonomialFrame K} {C : CyclicBlockData Ω} {m : ℕ} (hSB : BlockConditions F (frameFieldAlgClosure F) C m) :
    ∃ T' : BlockTower Ω, T'.IsBlockTower F ∧ T'.IsThick F ∧ T'.numBlocks = m ∧ ∀ l ≤ m, T'.stageField F l = C.level (frameFieldAlgClosure F) l := by
  obtain ⟨T', hT', hTh', hJ, -, hlev⟩ :=
    exists_thickTower_of_blockConditions F emptyTower (emptyTower_isTower F) (emptyTower_thick F) C m hSB
  refine ⟨T', hT', hTh', by rw [hJ, emptyTower_J, zero_add], fun l hl => ?_⟩
  have := hlev l hl
  rwa [emptyTower_J, zero_add, emptyTower_frameFieldAlgClosure] at this

theorem isThickTowerPair_level_of_blockConditions {F : MonomialFrame K} {C : CyclicBlockData Ω} {m : ℕ} (hSB : BlockConditions F (frameFieldAlgClosure F) C m) {l l' : ℕ}
    (h : l ≤ l') (hl' : l' ≤ m) : IsThickTowerPair F (C.level (frameFieldAlgClosure F) l) (C.level (frameFieldAlgClosure F) l') := by
  obtain ⟨T', hT', hTh', hJ, hlev⟩ := levels_eq_thickTower_of_blockConditions hSB
  exact ⟨T', hT', hTh', l, l', h, by omega, hlev l (by omega), hlev l' hl'⟩

theorem isMember_level_of_blockConditions {F : MonomialFrame K} {C : CyclicBlockData Ω} {m : ℕ} (hSB : BlockConditions F (frameFieldAlgClosure F) C m) {l : ℕ}
    (hl : l ≤ m) : IsThickTowerMember F (C.level (frameFieldAlgClosure F) l) := by
  obtain ⟨T', hT', hTh', hJ, hlev⟩ := levels_eq_thickTower_of_blockConditions hSB
  exact ⟨T', hT', hTh', l, by omega, hlev l hl⟩

theorem xpow_zero_eq_one {F : MonomialFrame K} (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h := hF.valuePow_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  have hne := hF.valuePow_ne_zero 0 (zero_mem _)
  have : F.valuePow 0 * (F.valuePow 0 - 1) = 0 := by rw [mul_sub, ← h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hne
  · exact sub_eq_zero.mp h1

theorem xpow_mul_xpow_neg {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow γ * F.valuePow (-γ) = 1 := by
  rw [← hF.valuePow_add γ hγ (-γ) (neg_mem hγ), add_neg_cancel, xpow_zero_eq_one hF]

theorem xpow_neg_mul_xpow_eq_one {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [mul_comm]; exact xpow_mul_xpow_neg hF hγ

theorem level_eq_relAlgClosure_subfield {F : MonomialFrame K} (hF : F.IsMonomialFrame) (C : CyclicBlockData Ω) (g : ℕ → ℕ → ℝ) {m : ℕ}
    (hg : ∀ l < m, ∀ t < C.blockSize l, g l t ∈ divisibleValueGroup K ∧ F.valuePow (-(g l t)) * C.elem l t ∈ K) :
    ∀ l ≤ m, ∃ E : IntermediateField k Ω, E ≤ K ∧ frameField F ≤ E ∧ C.level (frameFieldAlgClosure F) l = relAlgClosure E := by
  intro l
  induction l with
  | zero => intro _; exact ⟨frameField F, frameField_le_K hF, le_rfl, rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨E, hEK, hK0E, hE⟩ := ih (by omega)
    have hL0E : frameFieldAlgClosure F ≤ relAlgClosure E := relAlgClosure_mono hK0E
    set S : Set Ω := Set.range (fun t : Fin (C.blockSize l) => F.valuePow (-(g l t)) * C.elem l t) with hS
    refine ⟨IntermediateField.adjoin k ((E : Set Ω) ∪ S), ?_, ?_, ?_⟩
    · rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset hEK ?_
      rintro _ ⟨t, rfl⟩; exact (hg l (by omega) t t.isLt).2
    · exact le_trans hK0E (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha))
    · rw [level_succ_eq_relAlgClosureAdjoin, hE, relAlgClosureAdjoin]
      apply le_antisymm
      · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
        rw [IntermediateField.adjoin_le_iff]
        refine Set.union_subset ?_ ?_
        · exact relAlgClosure_mono (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha))
        · rintro _ ⟨t, rfl⟩
          have hγ := (hg l (by omega) t t.isLt).1
          have hx : F.valuePow (g l t) ∈ relAlgClosure (IntermediateField.adjoin k ((E : Set Ω) ∪ S)) :=
            relAlgClosure_mono (le_trans hK0E (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)))
              (xpow_mem_frameFieldAlgClosure hF hγ)
          have hz : F.valuePow (-(g l t)) * C.elem l t ∈ relAlgClosure (IntermediateField.adjoin k ((E : Set Ω) ∪ S)) :=
            Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩))
          have heq : C.blockFamily l t = F.valuePow (g l t) * (F.valuePow (-(g l t)) * C.elem l t) := by
            rw [← mul_assoc, xpow_mul_xpow_neg hF hγ, one_mul]; rfl
          show C.blockFamily l t ∈ _
          rw [heq]; exact mul_mem hx hz
      · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
        rw [IntermediateField.adjoin_le_iff]
        refine Set.union_subset ?_ ?_
        · intro a ha
          exact Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inl (Curves.Local.Derivations.le_relAlgClosure E ha)))
        · rintro _ ⟨t, rfl⟩
          have hγ := (hg l (by omega) t t.isLt).1
          have hx : F.valuePow (-(g l t)) ∈ IntermediateField.adjoin k ((relAlgClosure E : Set Ω) ∪ Set.range (C.blockFamily l)) :=
            IntermediateField.subset_adjoin _ _ (Or.inl (hL0E (xpow_mem_frameFieldAlgClosure hF (neg_mem hγ))))
          have hy : C.elem l t ∈ IntermediateField.adjoin k ((relAlgClosure E : Set Ω) ∪ Set.range (C.blockFamily l)) :=
            IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩)
          exact Curves.Local.Derivations.le_relAlgClosure _ (mul_mem hx hy)

theorem levelFieldFacts_level {F : MonomialFrame K} (hF : F.IsMonomialFrame) {C : CyclicBlockData Ω} {m : ℕ} (hSB : BlockConditions F (frameFieldAlgClosure F) C m)
    (g : ℕ → ℕ → ℝ) (hg : ∀ l < m, ∀ t < C.blockSize l, g l t ∈ divisibleValueGroup K ∧ F.valuePow (-(g l t)) * C.elem l t ∈ K) :
    LevelFieldFacts F (frameFieldAlgClosure F) (C.level (frameFieldAlgClosure F) m) := by
  obtain ⟨T, hT, hTh, hJ, hlev⟩ := levels_eq_thickTower_of_blockConditions hSB
  obtain ⟨E, hEK, -, hE⟩ := level_eq_relAlgClosure_subfield hF C g hg m le_rfl
  have hTL : T.stageField F T.numBlocks = C.level (frameFieldAlgClosure F) m := by rw [hJ]; exact hlev m le_rfl
  have hT0 : T.stageField F 0 = frameFieldAlgClosure F := hlev 0 (Nat.zero_le _)
  refine ⟨⟨T, hT, hTh, 0, Nat.zero_le _, hT0⟩, ⟨T, hT, hTh, T.numBlocks, le_rfl, hTL⟩,
    ⟨T, hT, hTh, 0, T.numBlocks, Nat.zero_le _, le_rfl, hT0, hTL⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨E, hEK, hE⟩⟩
  · have := T.L_mono F (Nat.zero_le T.numBlocks); rwa [hT0, hTL] at this
  · rw [hE, relAlgClosure_relAlgClosure]
  · rw [← hTL, ← hT0]; exact T.L_mono F (Nat.zero_le _)
  · rw [← hTL]; exact T.L_le_Ka hF hT _

theorem le_numElems_of_blockConditions {F : MonomialFrame K} (hO : DifferentialFormFacts K F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : BlockConditions F (frameFieldAlgClosure F) C m) (T' : BlockTower Ω) (hT' : T'.IsMaximalThick F) : m ≤ T'.numElems := by
  classical
  obtain ⟨T, hT, hTh, hmJ, -⟩ := levels_eq_thickTower_of_blockConditions hB
  obtain ⟨-, hc⟩ := hO.maxThickTower_facts.2.2.2.2.1 T T' hT hTh hT' T.numBlocks le_rfl
  have hcard : Fintype.card {p : T.Index // p.1.val < T.numBlocks} = Fintype.card T.Index :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun p => p.1.isLt))
  have hidx : T.numBlocks ≤ Fintype.card T.Index := by
    rw [Fintype.card_sigma]
    calc T.numBlocks = ∑ _j : Fin T.numBlocks, 1 := by simp
      _ ≤ ∑ j : Fin T.numBlocks, Fintype.card (Fin (T.blockLen j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Fintype.card_fin]; exact (hT j).1
  omega

end

end Foliation.AllRanks.Local.TerminalTower
