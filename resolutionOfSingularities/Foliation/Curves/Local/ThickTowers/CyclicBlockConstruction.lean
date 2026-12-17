import Foliation.Curves.Local.ThickTowers.BlockOfOrthogonalDifferentials

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

def IsCyclicBlock (F : MonomialFrame K) (φ' : ℝ) (M : IntermediateField k Ω) (q : ℕ) (y : ℕ → Ω) (β : ℝ)
    (c : ℕ → Ω) (μ ε : ℝ) : Prop :=
  (∀ t : Fin q, y t ∈ K) ∧ IsBreadthBlock K M (fun t : Fin q => y t) ∧
    (∀ t : Fin q, breadth M (y t) = ((β + (t : ℕ) * φ' : ℝ) : EReal)) ∧
    IsValuationOrthogonal M (fun t : Fin q => boundedDifferential M (y t)) ∧
    (∀ t : Fin q, differentialVal M (boundedDifferential M (y t)) = ((β + (t : ℕ) * φ' : ℝ) : EReal)) ∧
    (∀ t : Fin q, c t ∈ residueCoordAlgClosure F ∧ (c t ≠ 0 → ((q : ℝ) - t) * φ' ∈ divisibleValueGroup K)) ∧
    0 < μ ∧ 0 < ε

theorem cyclicBlockBreadthConditions_iff_forall_isCyclicBlock {F : MonomialFrame K} {L : IntermediateField k Ω} {φ' : ℝ} {C : CyclicBlockData Ω} {m : ℕ} :
    CyclicBlockBreadthConditions F L φ' C m ↔ ∀ l < m, IsCyclicBlock F φ' (C.levelField L l) (C.length l) (C.elem l) (C.β l) (C.coeff l) (C.μ l) (C.ε l) :=
  Iff.rfl

def cyclicNext (F : MonomialFrame K) (φ' : ℝ) (q : ℕ) (y c : ℕ → Ω) (t : ℕ) : Ω :=
  if t + 1 < q then y (t + 1)
  else ∑ s ∈ Finset.range q, c s * F.valuePow (((q : ℝ) - s) * φ') * y s

def LieDerivApproxCyclicNext (F : MonomialFrame K) (L : IntermediateField k Ω) (E : Derivation k Ω Ω) (φ' : ℝ)
    (M : IntermediateField k Ω) (q : ℕ) (y : ℕ → Ω) (β : ℝ) (c : ℕ → Ω) (μ ε : ℝ) : Prop :=
  ∀ t < q, ∀ ω : BoundedDifferentials L, ω - boundedDifferential L (y t) ∈ spanDifferentials L M →
    ((β + t * φ' - ε : ℝ) : EReal) < differentialVal L ω →
    ((β + t * φ' + φ' + μ : ℝ) : EReal) ≤
      differentialVal M (restrictForm L M (lieDerivative L E ω) - boundedDifferential M (cyclicNext F φ' q y c t))

theorem sH_iff_forall_lieDerivApproxCyclicNext {F : MonomialFrame K} {L : IntermediateField k Ω} {E : Derivation k Ω Ω} {φ' : ℝ}
    {C : CyclicBlockData Ω} {μ ε : ℕ → ℝ} {m : ℕ} :
    CyclicLieEstimate F L E φ' C μ ε m ↔
                     ∀ l < m, LieDerivApproxCyclicNext F L E φ' (C.levelField L l) (C.length l) (C.elem l) (C.β l) (C.coeff l) (μ l) (ε l) :=
  Iff.rfl

theorem exists_pos_le_of_forall_lt_pos (f : ℕ → ℝ) : ∀ n, (∀ i < n, 0 < f i) → ∃ μ : ℝ, 0 < μ ∧ ∀ i < n, μ ≤ f i
  | 0, _ => ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨μ, hμ, hle⟩ := exists_pos_le_of_forall_lt_pos f n (fun i hi => h i (by omega))
    refine ⟨min μ (f n), lt_min hμ (h n (by omega)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · exact le_trans (min_le_left _ _) (hle i h')
    · subst h'; exact min_le_right _ _

theorem differentialVal_boundedDifferential_sub_comm (M : IntermediateField k Ω) (a b : Ω) :
    differentialVal M (boundedDifferential M a - boundedDifferential M b) = differentialVal M (boundedDifferential M (b - a)) := by
  rw [← differentialVal_neg, neg_sub, boundedDifferential_sub']

theorem exists_isCyclicBlock_of_br_ne_top {F : MonomialFrame K} {S : CyclicBlockSetting K} (hL10 : LieBoundOnLevelDifferentials F S) (hL11 : GradedLieOperatorExistsUnique F S)
    (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ} (hS : CyclicBlockStructure K F S C m) (y0 : Ω) (hy0 : y0 ∈ K)
    (hbr : breadth (C.levelField S.tieField m) y0 ≠ ⊤) :
    ∃ (q : ℕ) (y : ℕ → Ω) (β : ℝ) (c : ℕ → Ω) (μ ε : ℝ),
      IsCyclicBlock F S.φ' (C.levelField S.tieField m) q y β c μ ε ∧ LieDerivApproxCyclicNext F S.tieField S.splitDerivation S.φ' (C.levelField S.tieField m) q y β c μ ε := by
  classical
  set M := C.levelField S.tieField m with hM
  have hO := hH.omegaFacts
  have hF : F.IsMonomialFrame := hH.std.2
  have hMF := levelFieldFacts_of_cyclicBlockBreadthConditions hH hS.1

  have hbot : breadth M y0 ≠ ⊥ := fun h => by
    have := nu_le_br M y0
    rw [h, le_bot_iff] at this
    exact nu_ne_bot' y0 this
  set β := (breadth M y0).toReal with hβdef
  have hβ : breadth M y0 = (β : EReal) := (EReal.coe_toReal hbr hbot).symm
  have hv0 : differentialVal M (boundedDifferential M y0) = β := by rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper, hβ]

  obtain ⟨μs, hμs, hμsle⟩ := exists_pos_le_of_forall_lt_pos C.μ m (fun i hi => (hS.1 i hi).2.2.2.2.2.2.1)
  have he : 0 < μs / 2 := by linarith
  have heμ : ∀ i < m, μs / 2 ≤ C.μ i / 2 := fun i hi => by have := hμsle i hi; linarith

  obtain ⟨y, a, hy0', hseq⟩ := exists_cyclicSequence hH hL11 hS he heμ β y0 hy0 (le_of_eq hv0.symm)
  let lam : ℕ → ℝ := fun t => β + t * S.φ'
  let ω : ℕ → BoundedDifferentials M := fun t => boundedDifferential M (y t)
  have hge : ∀ t, (lam t : EReal) ≤ differentialVal M (ω t) := fun t => (hseq t).2.2.2.2.2
  have h0 : differentialVal M (ω 0) = lam 0 := by
    show differentialVal M (boundedDifferential M (y 0)) = ((β + ((0 : ℕ) : ℝ) * S.φ' : ℝ) : EReal)
    rw [hy0', hv0]; simp

  obtain ⟨q, hq1, hGq, hGq1⟩ := exists_maximal_grClassesIndependent hO hMF.isMember_upper hge h0
  obtain ⟨g, hg, hrel⟩ := exists_homogeneous_relation hGq hGq1
  have hlam : ∀ t, lam t = lam 0 + t * S.φ' := fun t => by simp [lam]
  obtain ⟨c, hcκ, hcΓ, hrel'⟩ := exists_residue_constants_of_relation hF hO hMF.isMember_upper S.φ' hlam hge hg hrel

  obtain ⟨horth, hvq⟩ := orth_and_differentialVal_eq_of_grClassesIndependent hO hMF.isMember_upper hGq (fun t _ => hge t)

  obtain ⟨T, hT, hTh, -, hTM⟩ := exists_thickTower_through_lev hH hS.1 m le_rfl
  have hKa : ∀ i, y i ∈ algClosureInCompletion K := fun i => Derivations.le_relAlgClosure K ((hseq i).1)
  obtain ⟨hblk, hbrq⟩ := isBreadthBlock_and_br_eq_of_orth_boundedDifferential hO hT hTh hTM hMF.isBaseField_upper.1 (by omega) y lam hKa horth hvq

  have hD := hH.splitDerivation_mem_boundedDerivations
  have hDL := hH.splitDerivation_mapsTo_tieField
  have hcx : ∀ s < q, c s * F.valuePow (((q : ℝ) - s) * S.φ') ∈ M := by
    intro s hs
    by_cases hc0 : c s = 0
    · rw [hc0, zero_mul]; exact M.zero_mem
    · exact M.mul_mem (hMF.isBaseField_upper.2.1 (residueCoordAlgClosure_le_frameFieldAlgClosure (hcκ s)))
        (hMF.isBaseField_upper.2.1 (xpow_mem_frameFieldAlgClosure hF (hcΓ s hs hc0)))
  have herr : ∀ t < q, ((lam t + S.φ' : ℝ) : EReal) <
      differentialVal M (boundedDifferential M (S.splitDerivation (y t - a t)) - boundedDifferential M (cyclicNext F S.φ' q y c t)) := by
    intro t ht
    have hA : ((lam t + S.φ' : ℝ) : EReal) < differentialVal M (boundedDifferential M (y (t + 1) - S.splitDerivation (y t - a t))) := by
      rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper]; exact lt_of_lt_of_le (hseq t).2.2.2.2.1 (nu_le_br _ _)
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
    rw [hO.differentialVal_boundedDifferential_eq_breadth S.tieField hMF.isMember_lower]; exact lt_of_lt_of_le (hseq t).2.2.2.1 (nu_le_br _ _)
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
    rw [this, lieDerivative_add hD hDL, map_add, lieDerivative_boundedDifferential hD hDL, restrictForm_boundedDifferential hMF.lower_le_upper]
    abel
  rw [hsplit]
  exact le_trans (le_min h1 h2) (differentialVal_add M _ _)

theorem lev_eq_of_blocks_agree (C C' : CyclicBlockData Ω) (L : IntermediateField k Ω) (m : ℕ)
    (h : ∀ l < m, C'.length l = C.length l ∧ C'.elem l = C.elem l) : ∀ l ≤ m, C'.levelField L l = C.levelField L l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    obtain ⟨hq, hy⟩ := h l (by omega)
    rw [lev_succ, lev_succ, ih (by omega)]
    have e1 : Set.range (C'.block l) = C'.elem l '' {s | s < C'.length l} := range_seq_fin _ _
    have e2 : Set.range (C.block l) = C.elem l '' {s | s < C.length l} := range_seq_fin _ _
    rw [e1, e2, hq, hy]

theorem exists_next_cyclicBlock_or_forall_br_eq_top (F : MonomialFrame K) (S : CyclicBlockSetting K) : LieBoundOnLevelDifferentials F S → GradedLieOperatorExistsUnique F S → NextCyclicBlockExists F S := by
  intro hL10 hL11 hH C m hS
  classical
  by_cases hall : ∀ z ∈ K, breadth (C.levelField S.tieField m) z = ⊤
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨y0, hy0, hbr⟩ := hall
    obtain ⟨q, y, β, c, μ, ε, hB, hHl⟩ := exists_isCyclicBlock_of_br_ne_top hL10 hL11 hH hS y0 hy0 hbr
    let C' : CyclicBlockData Ω := ⟨fun l => if l = m then q else C.length l, fun l => if l = m then y else C.elem l,
      fun l => if l = m then β else C.β l, fun l => if l = m then c else C.coeff l,
      fun l => if l = m then μ else C.μ l, fun l => if l = m then ε else C.ε l⟩
    have hlev : ∀ l ≤ m, C'.levelField S.tieField l = C.levelField S.tieField l :=
      lev_eq_of_blocks_agree C C' S.tieField m (fun l hl => by simp [C', Nat.ne_of_lt hl])
    refine ⟨C', fun l hl => by simp [C', Nat.ne_of_lt hl], ?_, ?_⟩
    · rw [cyclicBlockBreadthConditions_iff_forall_isCyclicBlock]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · have := (cyclicBlockBreadthConditions_iff_forall_isCyclicBlock.mp hS.1) l h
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

theorem snoc_y_mem_of_mem (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) (hT : ∀ j t, T.generator j t ∈ K)
    (hz : ∀ t, z t ∈ K) : ∀ j t, (T.snoc z).generator j t ∈ K := by
  intro j
  induction j using Fin.lastCases with
  | last => intro t; rw [T.snoc_y_last_eq_fun]; exact hz _
  | cast j => intro t; rw [T.snoc_y_castSucc_eq_fun]; exact hT j _

theorem exists_thickTower_through_lev_elems_mem {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : CyclicBlockBreadthConditions F S.tieField S.φ' C m) : ∀ l ≤ m, ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧
      (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField l ∧ l ≤ T.numBlocks ∧ ∀ j t, T.generator j t ∈ K := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨T, hT, hTh, hL, hK⟩ := hH.tieField_isTowerTop
    exact ⟨T, hT, hTh, ⟨T.numBlocks, le_rfl, hL⟩, hL, Nat.zero_le _, hK⟩
  | succ l ih =>
    intro hl
    obtain ⟨T, hT, hTh, ⟨j, hj, hjL⟩, hTL, hlJ, hK⟩ := ih (by omega)
    obtain ⟨hyK, hblk, hbr, _⟩ := hB l (by omega)
    refine ⟨T.snoc (C.block l), (T.isTower_snoc_iff _ F).2 ⟨hT, hTL ▸ hblk⟩, thick_snoc T _ hTh ?_,
      ⟨j, by simp; omega, by rw [T.L_snoc_of_le _ F j hj]; exact hjL⟩, ?_, by simp; omega,
      snoc_y_mem_of_mem T _ hK hyK⟩
    · intro t; rw [hTL]; show breadth _ (C.elem l t) ≠ ⊤; rw [hbr t]; exact EReal.coe_ne_top _
    · rw [BlockTower.snoc_J, T.L_snoc_succ, hTL]; rfl

theorem length_le_numElems_of_cyclicBlockBreadthConditions {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : CyclicBlockBreadthConditions F S.tieField S.φ' C m) (T' : BlockTower Ω) (hT' : T'.IsMaximalThick F) : m ≤ T'.numElems := by
  classical
  obtain ⟨T, hT, hTh, -, -, hmJ, -⟩ := exists_thickTower_through_lev_elems_mem hH hB m le_rfl
  obtain ⟨-, hc⟩ := hH.omegaFacts.maxThickTower_facts.2.2.2.2.1 T T' hT hTh hT' T.numBlocks le_rfl
  have hcard : Fintype.card {p : T.Index // p.1.val < T.numBlocks} = Fintype.card T.Index :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun p => p.1.isLt))
  have hidx : T.numBlocks ≤ Fintype.card T.Index := by
    rw [Fintype.card_sigma]
    calc T.numBlocks = ∑ _j : Fin T.numBlocks, 1 := by simp
      _ ≤ ∑ j : Fin T.numBlocks, Fintype.card (Fin (T.blockLen j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Fintype.card_fin]; exact (hT j).1
  omega

def CyclicBlockData.zero : CyclicBlockData Ω := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0,
  fun _ => 0⟩

theorem exists_maximal_cyclicData (F : MonomialFrame K) (S : CyclicBlockSetting K) (hL10 : LieBoundOnLevelDifferentials F S) (hL11 : GradedLieOperatorExistsUnique F S)
    (hH : S.IsStandard F) :
    ∃ (C : CyclicBlockData Ω) (J : ℕ), CyclicBlockStructure K F S C J ∧ (∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤) ∧
      (∀ T' : BlockTower Ω, T'.IsMaximalThick F → J ≤ T'.numElems) ∧
      (∃ T : BlockTower Ω, T.IsMaximalThick F ∧ (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField J ∧
        ∀ j t, T.generator j t ∈ K) ∧
      ∃ K1 : IntermediateField k Ω, K1 ≤ K ∧ C.levelField S.tieField J = relAlgClosure K1 := by
  classical
  have hP1 := exists_next_cyclicBlock_or_forall_br_eq_top F S hL10 hL11 hH
  have key : ∀ n, (∃ (C : CyclicBlockData Ω) (J : ℕ), CyclicBlockStructure K F S C J ∧ ∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤) ∨
      ∃ C : CyclicBlockData Ω, CyclicBlockStructure K F S C n := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨CyclicBlockData.zero, cyclicBlockStructure_zero F S _⟩
    | succ n ih =>
      rcases ih with h | ⟨C, hC⟩
      · exact Or.inl h
      · rcases hP1 C n hC with h | ⟨C', -, hC'⟩
        · exact Or.inl ⟨C, n, hC, h⟩
        · exact Or.inr ⟨C', hC'⟩

  obtain ⟨T0, hT0, hTh0, hL0, -⟩ := hH.tieField_isTowerTop
  obtain ⟨T', hT', -⟩ := hH.omegaFacts.exists_maxThickTower.1 S.tieField ⟨T0, hT0, hTh0, T0.numBlocks, le_rfl, hL0⟩
  obtain ⟨C, J, hCJ, hinf⟩ : ∃ (C : CyclicBlockData Ω) (J : ℕ), CyclicBlockStructure K F S C J ∧
      ∀ z ∈ K, breadth (C.levelField S.tieField J) z = ⊤ := by
    rcases key (T'.numElems + 1) with h | ⟨C, hC⟩
    · exact h
    · have := length_le_numElems_of_cyclicBlockBreadthConditions hH hC.1 T' hT'; omega
  obtain ⟨T, hT, hTh, hjL, hTL, -, hK⟩ := exists_thickTower_through_lev_elems_mem hH hCJ.1 J le_rfl
  refine ⟨C, J, hCJ, hinf, fun T'' hT'' => length_le_numElems_of_cyclicBlockBreadthConditions hH hCJ.1 T'' hT'',
    ⟨T, ⟨hT, hTh, by rw [hTL]; exact hinf⟩, hjL, hTL, hK⟩, exists_lev_eq_relAlgClosure hH hCJ.1 J le_rfl⟩

end

end

end Foliation.Curves.Local.ThickTowers
