import Foliation.AllRanks.Local.DenseTowers.BlockRecursionInClosure
import Foliation.Curves.Local.ThickTowers.CyclicBlockConstruction

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.DenseTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

def BlockConditions (F : MonomialFrame K) (φ' : ℝ) (M : IntermediateField k Ω) (q : ℕ) (y : ℕ → Ω) (β : ℝ)
    (c : ℕ → Ω) (μ ε : ℝ) : Prop :=
  (∀ t : Fin q, y t ∈ algClosureInCompletion K) ∧ IsBreadthBlock K M (fun t : Fin q => y t) ∧
    (∀ t : Fin q, breadth M (y t) = ((β + (t : ℕ) * φ' : ℝ) : EReal)) ∧
    IsValuationOrthogonal M (fun t : Fin q => boundedDifferential M (y t)) ∧
    (∀ t : Fin q, differentialVal M (boundedDifferential M (y t)) = ((β + (t : ℕ) * φ' : ℝ) : EReal)) ∧
    (∀ t : Fin q, c t ∈ residueCoordAlgClosure F ∧ (c t ≠ 0 → ((q : ℝ) - t) * φ' ∈ divisibleValueGroup K)) ∧
    0 < μ ∧ 0 < ε

theorem blockConditionsBelow_iff {F : MonomialFrame K} {L : IntermediateField k Ω} {φ' : ℝ} {C : CyclicBlockData Ω} {m : ℕ} :
    BlockConditionsUpTo F L φ' C m ↔ ∀ l < m, BlockConditions F φ' (C.levelField L l) (C.length l) (C.elem l) (C.β l) (C.coeff l) (C.μ l) (C.ε l) :=
  Iff.rfl

theorem exists_newBlock {F : MonomialFrame K} {S : CyclicBlockSetting K} (hL10 : LieDerivativeValuationBound F S) (hL11 : GradedOperatorExistsUnique F S)
    (hH : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ} (hS : SplittingStructureUpTo K F S C m) (y0 : Ω) (hy0 : y0 ∈ algClosureInCompletion K)
    (hbr : breadth (C.levelField S.tieField m) y0 ≠ ⊤) :
    ∃ (q : ℕ) (y : ℕ → Ω) (β : ℝ) (c : ℕ → Ω) (μ ε : ℝ),
      BlockConditions F S.φ' (C.levelField S.tieField m) q y β c μ ε ∧ LieDerivApproxCyclicNext F S.tieField S.splitDerivation S.φ' (C.levelField S.tieField m) q y β c μ ε := by
  classical
  set M := C.levelField S.tieField m with hM
  have hO := hH.differentialFormFacts
  have hF : F.IsMonomialFrame := hH.isStandardFramedSetup.2
  have hMF := levelPairFacts_of_blockConditions hH hS.1

  have hbot : breadth M y0 ≠ ⊥ := fun h => by
    have := nu_le_br M y0
    rw [h, le_bot_iff] at this
    exact Curves.Local.ThickTowers.nu_ne_bot' y0 this
  set β := (breadth M y0).toReal with hβdef
  have hβ : breadth M y0 = (β : EReal) := (EReal.coe_toReal hbr hbot).symm
  have hv0 : differentialVal M (boundedDifferential M y0) = β := by rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.levelField_isMember, hβ]

  obtain ⟨μs, hμs, hμsle⟩ := exists_pos_le_of_forall_lt_pos C.μ m (fun i hi => (hS.1 i hi).2.2.2.2.2.2.1)
  have he : 0 < μs / 2 := by linarith
  have heμ : ∀ i < m, μs / 2 ≤ C.μ i / 2 := fun i hi => by have := hμsle i hi; linarith

  obtain ⟨y, a, hy0', hseq⟩ := exists_recursion_sequence hH hL11 hS he heμ β y0 hy0 (le_of_eq hv0.symm)
  let lam : ℕ → ℝ := fun t => β + t * S.φ'
  let ω : ℕ → BoundedDifferentials M := fun t => boundedDifferential M (y t)
  have hge : ∀ t, (lam t : EReal) ≤ differentialVal M (ω t) := fun t => (hseq t).2.2.2.2
  have h0 : differentialVal M (ω 0) = lam 0 := by
    show differentialVal M (boundedDifferential M (y 0)) = ((β + ((0 : ℕ) : ℝ) * S.φ' : ℝ) : EReal)
    rw [hy0', hv0]; simp

  obtain ⟨q, hq1, hGq, hGq1⟩ := exists_maximal_grClassesIndependent hO hMF.levelField_isMember hge h0
  obtain ⟨g, hg, hrel⟩ := exists_homogeneous_relation hGq hGq1
  have hlam : ∀ t, lam t = lam 0 + t * S.φ' := fun t => by simp [lam]
  obtain ⟨c, hcκ, hcΓ, hrel'⟩ := exists_residue_constants_of_relation hF hO hMF.levelField_isMember S.φ' hlam hge hg hrel

  obtain ⟨horth, hvq⟩ := orth_and_differentialVal_eq_of_grClassesIndependent hO hMF.levelField_isMember hGq (fun t _ => hge t)

  obtain ⟨T, hT, hTh, -, hTM⟩ := exists_thickTower_through_levels hH hS.1 m le_rfl
  have hKa : ∀ i, y i ∈ algClosureInCompletion K := fun i => (hseq i).1
  obtain ⟨hblk, hbrq⟩ := isBreadthBlock_and_br_eq_of_orth_boundedDifferential hO hT hTh hTM hMF.levelField_isBaseField.1 (by omega) y lam hKa horth hvq

  have hD := hH.splitting_mem_boundedDerivations
  have hDL := hH.splitting_mapsTo
  have hcx : ∀ s < q, c s * F.valuePow (((q : ℝ) - s) * S.φ') ∈ M := by
    intro s hs
    by_cases hc0 : c s = 0
    · rw [hc0, zero_mul]; exact M.zero_mem
    · exact M.mul_mem (hMF.levelField_isBaseField.2.1 (residueCoordAlgClosure_le_frameFieldAlgClosure (hcκ s)))
        (hMF.levelField_isBaseField.2.1 (xpow_mem_frameFieldAlgClosure hF (hcΓ s hs hc0)))
  have herr : ∀ t < q, ((lam t + S.φ' : ℝ) : EReal) <
      differentialVal M (boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t)) := by
    intro t ht
    have hA : ((lam t + S.φ' : ℝ) : EReal) < differentialVal M (boundedDifferential M (y (t + 1) - S.splitDerivation (y t - a t))) := by
      rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.levelField_isMember]; exact lt_of_lt_of_le (hseq t).2.2.2.1 (nu_le_br _ _)
    by_cases ht1 : t + 1 < q
    · have : cyclicNext F S.φ' q y c t = y (t + 1) := if_pos ht1
      rw [this, differentialVal_boundedDifferential_sub_comm]; exact hA
    · have hqt : t + 1 = q := by omega
      have hnext : boundedDifferential M (cyclicNext F S.φ' q y c t) =
          ∑ s ∈ Finset.range q, (c s * F.valuePow (((q : ℝ) - s) * S.φ')) • ω s := by
        unfold cyclicNext; rw [if_neg ht1, boundedDifferential_sum']
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        exact boundedDifferential_mul_of_mem (hcx s hs) _
      have hsplit : boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t) =
          (ω q - ∑ s ∈ Finset.range q, (c s * F.valuePow (((q : ℝ) - s) * S.φ')) • ω s) -
            (boundedDifferential M (y (t + 1)) - boundedDifferential M (S.splitDerivation (y t - a t))) := by
        rw [hnext, hqt]; abel
      have hlq : lam q = lam t + S.φ' := by simp only [lam]; rw [← hqt]; push_cast; ring
      rw [hsplit]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (differentialVal_sub M _ _)
      · rw [← hlq]; exact hrel'
      · rw [← boundedDifferential_sub']; exact hA
  have hη : ∀ t, t < q → ∃ η : ℝ, 0 < η ∧ ((lam t + S.φ' + η : ℝ) : EReal) ≤
      differentialVal M (boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t)) := by
    intro t ht
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp (herr t ht)
    refine ⟨x - (lam t + S.φ'), by rw [EReal.coe_lt_coe_iff] at hx1; linarith, ?_⟩
    rw [show lam t + S.φ' + (x - (lam t + S.φ')) = x by ring]; exact hx2.le
  choose! η hηpos hηle using hη
  obtain ⟨μ0, hμ0, hμ0le⟩ := exists_pos_le_of_forall_lt_pos η q hηpos
  refine ⟨q, y, β, c, min μ0 (μs / 2), μs / 2,
    ⟨fun t => (hseq t).1, hblk, fun t => hbrq t t.isLt, horth, fun t => hvq t t.isLt,
      fun t => ⟨hcκ t, hcΓ t t.isLt⟩, lt_min hμ0 he, he⟩, ?_⟩
  intro t ht ω' hω' hv'
  have haM := (hseq t).2.1
  set δ := ω' - boundedDifferential S.tieField (y t - a t) with hδdef
  have hδ : δ ∈ spanDifferentials S.tieField M := by
    have : δ = (ω' - boundedDifferential S.tieField (y t)) + boundedDifferential S.tieField (a t) := by rw [hδdef, boundedDifferential_sub']; abel
    rw [this]; exact add_mem hω' (Submodule.subset_span ⟨a t, haM, rfl⟩)
  have hvω1 : ((lam t - μs / 2 : ℝ) : EReal) < differentialVal S.tieField (boundedDifferential S.tieField (y t - a t)) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth S.tieField hMF.tieField_isMember]; exact lt_of_lt_of_le (hseq t).2.2.1 (nu_le_br _ _)
  have hvδ : ((lam t - μs / 2 : ℝ) : EReal) < differentialVal S.tieField δ :=
    lt_of_lt_of_le (lt_min hv' hvω1) (differentialVal_sub _ _ _)

  have hA := hL10 hH C m hS δ hδ (lam t - μs / 2) hvδ.le
  have hμstar : ((μs : ℝ) : EReal) ≤ C.muMin m :=
    le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (hμsle l hl)
  have h1 : ((lam t + S.φ' + min μ0 (μs / 2) : ℝ) : EReal) ≤
      differentialVal M (restrictForm S.tieField M (lieDerivative S.tieField S.splitDerivation δ)) := by
    refine le_trans ?_ hA
    calc ((lam t + S.φ' + min μ0 (μs / 2) : ℝ) : EReal)
        ≤ ((lam t - μs / 2 + S.φ' + μs : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by have := min_le_right μ0 (μs / 2); linarith)
      _ = ((lam t - μs / 2 : ℝ) : EReal) + (S.φ' : EReal) + (μs : EReal) := by
          rw [EReal.coe_add, EReal.coe_add]
      _ ≤ _ := add_le_add le_rfl hμstar
  have h2 : ((lam t + S.φ' + min μ0 (μs / 2) : ℝ) : EReal) ≤
      differentialVal M (boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t)) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by
      have := min_le_left μ0 (μs / 2); have := hμ0le t ht; linarith)) (hηle t ht)
  have hsplit : restrictForm S.tieField M (lieDerivative S.tieField S.splitDerivation ω') - boundedDifferential M (cyclicNext F S.φ' q y c t) =
      restrictForm S.tieField M (lieDerivative S.tieField S.splitDerivation δ) + (boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t)) := by
    have : ω' = δ + boundedDifferential S.tieField (y t - a t) := by rw [hδdef]; abel
    rw [this, lieDerivative_add hD hDL, map_add, lieDerivative_boundedDifferential hD hDL, restrictForm_boundedDifferential hMF.tieField_le_levelField]
    abel
  rw [hsplit]
  exact le_trans (le_min h1 h2) (differentialVal_add M _ _)

theorem exists_next_block_or_breadth_eq_top (F : MonomialFrame K) (S : CyclicBlockSetting K) : LieDerivativeValuationBound F S → GradedOperatorExistsUnique F S → NextBlockExists F S := by
  intro hL10 hL11 hH C m hS
  classical
  by_cases hall : ∀ z ∈ K, breadth (C.levelField S.tieField m) z = ⊤
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨y0, hy0, hbr⟩ := hall
    obtain ⟨q, y, β, c, μ, ε, hB, hHl⟩ := exists_newBlock hL10 hL11 hH hS y0 (Curves.Local.Derivations.le_relAlgClosure K hy0) hbr
    let C' : CyclicBlockData Ω := ⟨fun l => if l = m then q else C.length l, fun l => if l = m then y else C.elem l,
      fun l => if l = m then β else C.β l, fun l => if l = m then c else C.coeff l,
      fun l => if l = m then μ else C.μ l, fun l => if l = m then ε else C.ε l⟩
    have hlev : ∀ l ≤ m, C'.levelField S.tieField l = C.levelField S.tieField l :=
      lev_eq_of_blocks_agree C C' S.tieField m (fun l hl => by simp [C', Nat.ne_of_lt hl])
    refine ⟨C', fun l hl => by simp [C', Nat.ne_of_lt hl], ?_, ?_⟩
    · rw [blockConditionsBelow_iff]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · have := (blockConditionsBelow_iff.mp hS.1) l h
        rw [hlev l h.le]
        simp only [C', if_neg (Nat.ne_of_lt h)]
        exact this
      · subst h
        rw [hlev l le_rfl]
        simp only [C']
        exact hB
    · rw [sH_iff_forall_lieDerivApproxCyclicNext]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · have := (sH_iff_forall_lieDerivApproxCyclicNext.mp hS.2) l h
        rw [hlev l h.le]
        simp only [C', if_neg (Nat.ne_of_lt h)]
        exact this
      · subst h
        rw [hlev l le_rfl]
        simp only [C']
        exact hHl

theorem exists_thickTower_through_levels_with_blocks {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : BlockConditionsUpTo F S.tieField S.φ' C m) : ∀ l ≤ m, ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧
      (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField l ∧ l ≤ T.numBlocks := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨T, hT, hTh, hL, _⟩ := hH.exists_thickTower
    exact ⟨T, hT, hTh, ⟨T.numBlocks, le_rfl, hL⟩, hL, Nat.zero_le _⟩
  | succ l ih =>
    intro hl
    obtain ⟨T, hT, hTh, ⟨j, hj, hjL⟩, hTL, hlJ⟩ := ih (by omega)
    obtain ⟨_, hblk, hbr, _⟩ := hB l (by omega)
    refine ⟨T.snoc (C.block l), (T.isTower_snoc_iff _ F).2 ⟨hT, hTL ▸ hblk⟩, thick_snoc T _ hTh ?_,
      ⟨j, by simp; omega, by rw [T.L_snoc_of_le _ F j hj]; exact hjL⟩, ?_, by simp; omega⟩
    · intro t; rw [hTL]; show breadth _ (C.elem l t) ≠ ⊤; rw [hbr t]; exact EReal.coe_ne_top _
    · rw [BlockTower.snoc_J, T.L_snoc_succ, hTL]; rfl

theorem numBlocks_le_trdeg {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : SplittingHypotheses F S) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : BlockConditionsUpTo F S.tieField S.φ' C m) (T' : BlockTower Ω) (hT' : T'.IsMaximalThick F) : m ≤ T'.numElems := by
  classical
  obtain ⟨T, hT, hTh, -, -, hmJ⟩ := exists_thickTower_through_levels_with_blocks hH hB m le_rfl
  obtain ⟨-, hc⟩ := hH.differentialFormFacts.maxThickTower_facts.2.2.2.2.1 T T' hT hTh hT' T.numBlocks le_rfl
  have hcard : Fintype.card {p : T.Index // p.1.val < T.numBlocks} = Fintype.card T.Index :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun p => p.1.isLt))
  have hidx : T.numBlocks ≤ Fintype.card T.Index := by
    rw [Fintype.card_sigma]
    calc T.numBlocks = ∑ _j : Fin T.numBlocks, 1 := by simp
      _ ≤ ∑ j : Fin T.numBlocks, Fintype.card (Fin (T.blockLen j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Fintype.card_fin]; exact (hT j).1
  omega

theorem exists_complete_cyclicBlocks (F : MonomialFrame K) (S : CyclicBlockSetting K) (hL10 : LieDerivativeValuationBound F S) (hL11 : GradedOperatorExistsUnique F S)
    (hH : SplittingHypotheses F S) :
    ∃ (C : CyclicBlockData Ω) (J : ℕ), SplittingStructureUpTo K F S C J ∧ (∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤) ∧
      (∀ T' : BlockTower Ω, T'.IsMaximalThick F → J ≤ T'.numElems) ∧
      (∃ T : BlockTower Ω, T.IsMaximalThick F ∧ (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField J) := by
  classical
  have hP1 := exists_next_block_or_breadth_eq_top F S hL10 hL11 hH
  have key : ∀ n, (∃ (C : CyclicBlockData Ω) (J : ℕ), SplittingStructureUpTo K F S C J ∧ ∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤) ∨
      ∃ C : CyclicBlockData Ω, SplittingStructureUpTo K F S C n := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨CyclicBlockData.zero, splittingStructureUpTo_zero F S _⟩
    | succ n ih =>
      rcases ih with h | ⟨C, hC⟩
      · exact Or.inl h
      · rcases hP1 C n hC with h | ⟨C', -, hC'⟩
        · exact Or.inl ⟨C, n, hC, h⟩
        · exact Or.inr ⟨C', hC'⟩

  obtain ⟨T0, hT0, hTh0, hL0, -⟩ := hH.exists_thickTower
  obtain ⟨T', hT', -⟩ := hH.differentialFormFacts.exists_maxThickTower.1 S.tieField ⟨T0, hT0, hTh0, T0.numBlocks, le_rfl, hL0⟩
  obtain ⟨C, J, hCJ, hinf⟩ : ∃ (C : CyclicBlockData Ω) (J : ℕ), SplittingStructureUpTo K F S C J ∧
      ∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤ := by
    rcases key (T'.numElems + 1) with h | ⟨C, hC⟩
    · exact h
    · have := numBlocks_le_trdeg hH hC.1 T' hT'; omega
  obtain ⟨T, hT, hTh, hjL, hTL, -⟩ := exists_thickTower_through_levels_with_blocks hH hCJ.1 J le_rfl
  exact ⟨C, J, hCJ, hinf, fun T'' hT'' => numBlocks_le_trdeg hH hCJ.1 T'' hT'',
    ⟨T, ⟨hT, hTh, by rw [hTL]; exact hinf⟩, hjL, hTL⟩⟩

end

end

end Foliation.AllRanks.Local.DenseTowers
