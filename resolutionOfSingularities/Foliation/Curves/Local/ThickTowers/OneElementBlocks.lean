import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CharZero Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem y_eq_singletonBlockElem {m : ℕ} (hm : m < T.numBlocks) (hq : T.blockLen ⟨m, hm⟩ = 1) (t : Fin (T.blockLen ⟨m, hm⟩)) :
    T.generator ⟨m, hm⟩ t = singletonBlockElem T m := by
  have h0 : 0 < T.blockLen ⟨m, hm⟩ := by omega
  unfold singletonBlockElem
  rw [dif_pos hm, dif_pos h0]
  exact congrArg _ (Fin.ext (by have := t.isLt; show t.val = 0; omega))

theorem L_eq_of_same_singletonBlocks (T T' : BlockTower Ω) (i : ℕ) (hi : i ≤ T.numBlocks) (hi' : i ≤ T'.numBlocks)
    (hq : ∀ b : Fin T.numBlocks, b.val < i → T.blockLen b = 1) (hq' : ∀ b : Fin T'.numBlocks, b.val < i → T'.blockLen b = 1)
    (he : ∀ m, m < i → singletonBlockElem T' m = singletonBlockElem T m) : ∀ m ≤ i, T.stageField F m = T'.stageField F m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hmT : m < T.numBlocks := by omega
    have hmT' : m < T'.numBlocks := by omega
    have h1 := hq ⟨m, hmT⟩ (by simp; omega)
    have h2 := hq' ⟨m, hmT'⟩ (by simp; omega)
    rw [← relAlgClosureAdjoin_singleton_eq_L_succ hmT h1 (y_eq_singletonBlockElem hmT h1), ← relAlgClosureAdjoin_singleton_eq_L_succ hmT' h2 (y_eq_singletonBlockElem hmT' h2),
      ih (by omega), he m (by omega)]

theorem br_ne_bot (L : IntermediateField k Ω) (h : Ω) : breadth L h ≠ ⊥ := by
  intro hb
  have : addVal (h - ((0 : L) : Ω)) ≤ breadth L h := by
    unfold breadth; exact le_iSup (fun b : L => addVal (h - (b : Ω))) 0
  rw [hb, le_bot_iff] at this
  exact nu_ne_bot' _ this

theorem eta_ne_bot (c : TowerChart F T) : c.totalGap ≠ ⊥ := by
  unfold TowerChart.totalGap
  refine Finset.sum_induction _ (· ≠ ⊥) (fun a b ha hb => EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    (by simp) ?_
  intro p _
  rw [sub_eq_add_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨br_ne_bot _ _, by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _⟩

namespace AdaptedTowerData
variable {D : Derivation k Ω Ω} (A : AdaptedTowerData F D)

theorem L_eq_splitTower_L : ∀ m ≤ A.tieLength, A.tower.stageField F m = A.splitTower.stageField F m :=
  L_eq_of_same_singletonBlocks A.tower A.splitTower A.tieLength A.tieLength_le A.tieLength_le_splitTower A.tieBlock_card_eq_one (fun b hb => (A.splitTower_tie b hb).1)
    (fun m hm => (A.splitTower_tie ⟨m, by have := A.tieLength_le_splitTower; omega⟩ hm).2)

noncomputable def natChartEta : ℝ := A.splitChart.totalGap.toReal

theorem natChartEta_eq : A.splitChart.totalGap = (A.natChartEta : EReal) :=
  (EReal.coe_toReal (ne_top_of_lt A.splitChart_eta_lt) (eta_ne_bot A.splitChart)).symm

theorem natChartEta_lt : A.natChartEta < A.τ / 4 := by
  have h := A.splitChart_eta_lt
  rw [A.natChartEta_eq] at h
  exact EReal.coe_lt_coe_iff.mp h

noncomputable def splitFrame (hF : F.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F)
    (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    AlgebraicSplitFrame k Ω (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ A.splitTower.Index) (A.tower.stageField F (A.tieLength - 1)) :=
  AlgebraicSplitFrame.ofChartOver hF A.splitChart A.splitTower_isMaxThick A.splitChart_isChart hL10 hL14 hL15 hB A.natChartEta A.natChartEta_eq (A.tieLength - 1)
    (by have := A.tieLength_le_splitTower; omega) (A.tower.stageField F (A.tieLength - 1)) (A.L_eq_splitTower_L (A.tieLength - 1) (by omega)).symm

theorem splitFrame_η (hF : F.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F)
    (hB : TowerFieldsBasicFacts K F) : (A.splitFrame hF hL10 hL14 hL15 hB).η < A.τ / 4 := A.natChartEta_lt

noncomputable def natFrame [CharZero k] (hset : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) : BaseDualFrame F :=
  BaseDualFrame.ofChart hF hL10 hL15 hB A.splitTower_isMaxThick A.splitChart A.splitChart_isChart hset hL14 A.natChartEta A.natChartEta_eq

theorem natFrame_η [CharZero k] (hset : IsCompletedAlgClosureSetup K) (hF : F.IsMonomialFrame)
    (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    (A.natFrame hset hF hL10 hL14 hL15 hB).η < A.τ / 4 := A.natChartEta_lt

theorem splittingHypothesesAdjoin (hi : 0 < A.tieLength) (hF : F.IsMonomialFrame) (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F)
    (hL7 : ChartRingsRegularHenselisation K F) (hL8 : ExistsChartWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F) (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) :
    SplittingHypothesesAdjoin D (A.tower.stageField F (A.tieLength - 1)) (singletonBlockElem A.tower (A.tieLength - 1)) A.φ A.φ' A.τ := by
  have hm : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
  have hq : A.tower.blockLen ⟨A.tieLength - 1, hm⟩ = 1 := A.tieBlock_card_eq_one _ (by simp; omega)
  have hw := y_eq_singletonBlockElem hm hq
  have hii : A.tieLength - 1 + 1 = A.tieLength := by omega
  refine ⟨A.hφ, ?_, ?_, A.hτ, (A.tie_spec hi).2, ?_, derivation_mapsTo_relAlgClosureAdjoin_of_tie _ _⟩
  · rw [relAlgClosureAdjoin_singleton_eq_L_succ hm hq hw, hii]; exact A.derivationOrderOn_tieField_eq
  · by_cases htop : derivationOrderOn (A.tower.stageField F (A.tieLength - 1)) (fun h => D h) = ⊤
    · rw [htop]; exact le_top
    · rw [← (A.tie_spec hi).1 htop]
  · exact derivationOrderOn_tieDerivation_eq_of_maxThick hF hD1 hB hL7 hL8 hL10 hL14 hL15 A.isMaxThick hm hq hw (A.tie_spec hi).2

theorem splittingHypothesesBase (hi : A.tieLength = 0) (hF : F.IsMonomialFrame) :
    SplittingHypothesesBase D F (Sum.elim A.residueX A.residueT) A.φ A.τ := by
  obtain ⟨hφ0, -, hab, hbb⟩ := A.noTie_spec hi
  refine ⟨hF, A.hφ, hφ0, ?_, A.hτ, ?_, derivation_mapsTo_frameFieldAlgClosure_of_residues _ ?_⟩
  · have := A.derivationOrderOn_tieField_eq; rw [hi] at this; exact this
  · rintro (l | j)
    · exact (hab l).2
    · simpa using (hbb j).2
  · rintro (l | j)
    · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hab l).1
    · exact residueCoordAlgClosure_le_frameFieldAlgClosure (hbb j).1

end AdaptedTowerData

end Foliation.Curves.Local.ThickTowers
