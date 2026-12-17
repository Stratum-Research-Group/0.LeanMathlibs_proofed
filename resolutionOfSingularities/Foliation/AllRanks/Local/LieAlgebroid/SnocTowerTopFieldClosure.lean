import Foliation.Curves.Local.Derivations.TowerSnoc
import Foliation.Curves.Local.Derivations.ChartCoordinates

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω)

def fieldBelowLevel' (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ {v | ∃ q : T.Index, q.1.val < j ∧ T.elemAt q = v})

theorem fieldBelowLevel'_mono {j j' : ℕ} (h : j ≤ j') : fieldBelowLevel' F T j ≤ fieldBelowLevel' F T j' := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ ?_
  rcases hx with hx | ⟨q, hq, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨q, by omega, rfl⟩

theorem towerField_le_relAlgClosure_fieldBelowLevel' : ∀ j, T.stageField F j ≤ relAlgClosure (fieldBelowLevel' F T j)
  | 0 => by
    show relAlgClosure (frameField F) ≤ _
    refine relAlgClosure_mono (IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
  | j + 1 => by
    have ih := towerField_le_relAlgClosure_fieldBelowLevel' j
    rw [BlockTower.stageField]
    split_ifs with h
    · refine relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (IntermediateField.adjoin_le_iff.2 ?_)
      rintro x (hx | ⟨t, rfl⟩)
      · exact relAlgClosure_mono (fieldBelowLevel'_mono F T (Nat.le_succ j)) (ih hx)
      · exact le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨⟨⟨j, h⟩, t⟩, Nat.lt_succ_self j, rfl⟩))
    · exact ih.trans (relAlgClosure_mono (fieldBelowLevel'_mono F T (Nat.le_succ j)))

theorem tower_yy_mem_top_L (q : T.Index) : T.elemAt q ∈ T.stageField F T.numBlocks := by
  have h1 : T.elemAt q ∈ T.stageField F (q.1.val + 1) := by
    rw [BlockTower.stageField, dif_pos q.1.isLt]
    refine le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨q.2, rfl⟩))
  exact T.L_mono F (Nat.succ_le_of_lt q.1.isLt) h1

theorem fieldBelowLevel'_top_le_L (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) : fieldBelowLevel' F T T.numBlocks ≤ T.stageField F T.numBlocks := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  have hL0 : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := (isBaseField_L_of_isTower hF hT T.numBlocks).2.1
  rintro x ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨q, -, rfl⟩)
  · exact hL0 (le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inl ⟨i, rfl⟩)))
  · exact hL0 (le_relAlgClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)))
  · exact tower_yy_mem_top_L F T q

variable {n : ℕ} (z : Fin n → Ω)

theorem adjoin_snoc_lower_eq_fieldBelowLevel' : IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪
      {v | ∃ p : (T.snoc z).Index, p.1.val < T.numBlocks ∧ (T.snoc z).elemAt p = v}) = fieldBelowLevel' F T T.numBlocks := by
  unfold fieldBelowLevel'
  congr 1
  ext v
  simp only [Set.mem_union, Set.mem_setOf_eq]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    rcases BlockTower.snoc_idx_cases T z p with ⟨q, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨q, q.1.isLt, (BlockTower.yy_castSuccIdx T z q).symm⟩
    · exact absurd hp (by simp [BlockTower.lastIdx])
  · rintro ⟨q, -, rfl⟩
    exact ⟨T.castSuccIdx z q, by simp [BlockTower.castSuccIdx], BlockTower.yy_castSuccIdx T z q⟩

theorem towerField_top_le_relAlgClosure_adjoin_snoc (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) :
    T.stageField F T.numBlocks ≤ relAlgClosure (IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪
      {v | ∃ p : (T.snoc z).Index, p.1.val < T.numBlocks ∧ (T.snoc z).elemAt p = v})) ∧
    relAlgClosure (IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪
      {v | ∃ p : (T.snoc z).Index, p.1.val < T.numBlocks ∧ (T.snoc z).elemAt p = v})) ≤ T.stageField F T.numBlocks := by
  rw [adjoin_snoc_lower_eq_fieldBelowLevel' F T z]
  refine ⟨towerField_le_relAlgClosure_fieldBelowLevel' F T T.numBlocks, ?_⟩
  have h := relAlgClosure_mono (fieldBelowLevel'_top_le_L F T hF hT)
  rwa [(isBaseField_L_of_isTower hF hT T.numBlocks).1] at h

end Foliation.AllRanks.Local.LieAlgebroid
