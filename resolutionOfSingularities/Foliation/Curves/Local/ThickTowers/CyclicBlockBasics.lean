import Foliation.Curves.Local.ThickTowers.CyclicBlocks
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.TowerSnoc
import Foliation.Curves.Local.Derivations.NegLogNormBasic

open scoped NNReal Topology
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem boundedDifferential_add' (L : IntermediateField k Ω) (a b : Ω) : boundedDifferential L (a + b) = boundedDifferential L a + boundedDifferential L b := by
  ext θ; exact map_add (θ : Derivation k Ω Ω) a b

theorem boundedDifferential_sub' (L : IntermediateField k Ω) (a b : Ω) : boundedDifferential L (a - b) = boundedDifferential L a - boundedDifferential L b := by
  ext θ; exact map_sub (θ : Derivation k Ω Ω) a b

theorem boundedDifferential_mul_of_mem {L : IntermediateField k Ω} {a : Ω} (ha : a ∈ L) (b : Ω) :
    boundedDifferential L (a * b) = a • boundedDifferential L b := by
  ext θ
  show (θ : Derivation k Ω Ω) (a * b) = a * (θ : Derivation k Ω Ω) b
  rw [Derivation.leibniz, θ.2.2 a ha]; simp

theorem boundedDifferential_sum' (L : IntermediateField k Ω) {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    boundedDifferential L (∑ i ∈ s, f i) = ∑ i ∈ s, boundedDifferential L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext θ; simp [boundedDifferential]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, boundedDifferential_add', ih]

theorem nu_le_br (L : IntermediateField k Ω) (h : Ω) : addVal h ≤ breadth L h := by
  unfold breadth
  refine le_trans ?_ (le_iSup _ (⟨0, L.zero_mem⟩ : L))
  simp

theorem br_eq_top_of_mem {L : IntermediateField k Ω} {h : Ω} (hh : h ∈ L) : breadth L h = ⊤ := by
  unfold breadth
  refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ (⟨h, hh⟩ : L)))
  simp [nu_zero_eq_top]

theorem thick_snoc {F : MonomialFrame K} (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) (hT : T.IsThick F)
    (hz : ∀ t, breadth (T.stageField F T.numBlocks) (z t) ≠ ⊤) : (T.snoc z).IsThick F := by
  intro p
  rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
  · rw [BlockTower.b_castSuccIdx]; exact hT p'
  · rw [BlockTower.b_lastIdx]; exact hz t

theorem lev_succ (C : CyclicBlockData Ω) (L : IntermediateField k Ω) (l : ℕ) :
    C.levelField L (l + 1) = relAlgClosureAdjoin (C.levelField L l) (Set.range (C.block l)) := rfl

theorem exists_thickTower_through_lev {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : CyclicBlockBreadthConditions F S.tieField S.φ' C m) : ∀ l ≤ m, ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧
      (∃ j ≤ T.numBlocks, T.stageField F j = S.tieField) ∧ T.stageField F T.numBlocks = C.levelField S.tieField l := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨T, hT, hTh, hL, _⟩ := hH.tieField_isTowerTop
    exact ⟨T, hT, hTh, ⟨T.numBlocks, le_rfl, hL⟩, hL⟩
  | succ l ih =>
    intro hl
    obtain ⟨T, hT, hTh, ⟨j, hj, hjL⟩, hTL⟩ := ih (by omega)
    obtain ⟨_, hblk, hbr, _⟩ := hB l (by omega)
    refine ⟨T.snoc (C.block l), (T.isTower_snoc_iff _ F).2 ⟨hT, hTL ▸ hblk⟩, thick_snoc T _ hTh ?_,
      ⟨j, by simp; omega, by rw [T.L_snoc_of_le _ F j hj]; exact hjL⟩, ?_⟩
    · intro t; rw [hTL]; show breadth _ (C.elem l t) ≠ ⊤; rw [hbr t]; exact EReal.coe_ne_top _
    · rw [BlockTower.snoc_J, T.L_snoc_succ, hTL]; rfl

theorem exists_lev_eq_relAlgClosure {F : MonomialFrame K} {S : CyclicBlockSetting K} (hH : S.IsStandard F) {C : CyclicBlockData Ω} {m : ℕ}
    (hB : CyclicBlockBreadthConditions F S.tieField S.φ' C m) : ∀ l ≤ m, ∃ E : IntermediateField k Ω, E ≤ K ∧
      C.levelField S.tieField l = relAlgClosure E := by
  intro l
  induction l with
  | zero => intro _; exact hH.exists_le_tieField_eq_relAlgClosure
  | succ l ih =>
    intro hl
    obtain ⟨E, hEK, hE⟩ := ih (by omega)
    obtain ⟨hyK, _⟩ := hB l (by omega)
    refine ⟨IntermediateField.adjoin k ((E : Set Ω) ∪ Set.range (C.block l)), ?_, ?_⟩
    · rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset hEK ?_
      rintro _ ⟨t, rfl⟩; exact hyK t
    · rw [lev_succ, hE, relAlgClosureAdjoin]
      apply le_antisymm
      · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
        rw [IntermediateField.adjoin_le_iff]
        refine Set.union_subset ?_ ?_
        · exact relAlgClosure_mono (fun a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha))
        · exact fun a ha => Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ha))
      · apply relAlgClosure_mono
        apply IntermediateField.adjoin.mono
        exact Set.union_subset_union_left _ (Derivations.le_relAlgClosure E)

end

end

end Foliation.Curves.Local.ThickTowers
