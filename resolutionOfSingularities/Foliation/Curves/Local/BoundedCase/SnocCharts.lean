import Foliation.Curves.Local.BoundedCase.GoodChartStatements

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section Assign
variable (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω)

def snocAssignment (d : T.Index → Ω × ℝ) (zd : BlockData Ω n) : (T.snoc z).Index → Ω × ℝ :=
  fun p => if h : (p.1 : ℕ) < T.numBlocks then d ⟨⟨p.1, h⟩, Fin.cast (dif_pos h) p.2⟩
    else (zd.center (Fin.cast (dif_neg h) p.2), zd.radius (Fin.cast (dif_neg h) p.2))

theorem snocAssignment_castSuccIdx (d : T.Index → Ω × ℝ) (zd : BlockData Ω n) (p : T.Index) :
    snocAssignment T z d zd (T.castSuccIdx z p) = d p := by
  obtain ⟨j, t⟩ := p
  simp only [snocAssignment]
  split
  · rfl
  · rename_i h; exact absurd j.isLt h

theorem snocAssignment_lastIdx (d : T.Index → Ω × ℝ) (zd : BlockData Ω n) (t : Fin n) :
    snocAssignment T z d zd (T.lastIdx z t) = (zd.center t, zd.radius t) := by
  simp only [snocAssignment]
  split
  · rename_i h; exact absurd h (lt_irrefl T.numBlocks)
  · rfl

theorem snocAssignment_eq_of_agree {d d' : T.Index → Ω × ℝ} (zd : BlockData Ω n) {j : ℕ}
    (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) :
    ∀ p : (T.snoc z).Index, j ≤ p.1.val → snocAssignment T z d zd p = snocAssignment T z d' zd p := by
  intro p hp
  rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
  · rw [snocAssignment_castSuccIdx, snocAssignment_castSuccIdx]
    exact h p' hp
  · rw [snocAssignment_lastIdx, snocAssignment_lastIdx]

end Assign

end Foliation.Curves.Local.BoundedCase

namespace Foliation.Curves.Local.Derivations.TowerChart
open BoundedCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}
variable {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem dat_eq_snocAssignment (c : TowerChart F (T.snoc z)) : c.dataPairs = snocAssignment T z c.restrict.dataPairs c.lastBlockData := by
  funext p
  rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
  · rw [snocAssignment_castSuccIdx]; rfl
  · rw [snocAssignment_lastIdx]; rfl

def snocWith (c0 : TowerChart F T) (zd : BlockData Ω n) : TowerChart F (T.snoc z) where
  toBaseChart := c0.toBaseChart
  center p := (snocAssignment T z c0.dataPairs zd p).1
  radius p := (snocAssignment T z c0.dataPairs zd p).2

@[simp] theorem snocWith_toBase (c0 : TowerChart F T) (zd : BlockData Ω n) :
    (snocWith (z := z) c0 zd).toBaseChart = c0.toBaseChart := rfl

theorem restrict_snocWith (c0 : TowerChart F T) (zd : BlockData Ω n) : (snocWith (z := z) c0 zd).restrict = c0 := by
  obtain ⟨b, a, rho⟩ := c0
  simp only [restrict, snocWith]
  congr 1 <;> funext p <;> rw [snocAssignment_castSuccIdx] <;> rfl

theorem lastBlockData_snocWith (c0 : TowerChart F T) (zd : BlockData Ω n) :
    (snocWith (z := z) c0 zd).lastBlockData = zd := by
  obtain ⟨a, rho⟩ := zd
  simp only [lastBlockData, snocWith]
  congr 1 <;> funext t <;> rw [snocAssignment_lastIdx]

end Foliation.Curves.Local.Derivations.TowerChart

namespace Foliation.Curves.Local.ThickTowers.RequirementRules
open Derivations BoundedCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}
variable {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

open Classical in

noncomputable def restrictTo (Q : RequirementRules (T.snoc z)) (zd : BlockData Ω n) : RequirementRules T where
  required j d := if j ≤ T.numBlocks then Q.required j (snocAssignment T z d zd) else ∅
  latticeExponents j d := (if j ≤ T.numBlocks then Q.latticeExponents j (snocAssignment T z d zd) else ∅) ∪
                   (if j = T.numBlocks then Q.latticeExponents (T.numBlocks + 1) (snocAssignment T z d zd) else ∅)
  maxIdealExponents j d := (if j ≤ T.numBlocks then Q.maxIdealExponents j (snocAssignment T z d zd) else ∅) ∪
                   (if j = T.numBlocks then Q.maxIdealExponents (T.numBlocks + 1) (snocAssignment T z d zd) else ∅)
  residueConstants j d := (if j ≤ T.numBlocks then Q.residueConstants j (snocAssignment T z d zd) else ∅) ∪
                  (if j = T.numBlocks then Q.residueConstants (T.numBlocks + 1) (snocAssignment T z d zd) else ∅)

theorem restrictTo_isAdmissible (Q : RequirementRules (T.snoc z)) (hQ : Q.IsAdmissible F) (zd : BlockData Ω n) :
    (Q.restrictTo zd).IsAdmissible F := by
  obtain ⟨hdep, hO, hE, hEp, hcs⟩ := hQ

  have htop : ∀ d d' : T.Index → Ω × ℝ, ∀ p : (T.snoc z).Index, T.numBlocks + 1 ≤ p.1.val →
      snocAssignment T z d zd p = snocAssignment T z d' zd p := by
    intro d d' p hp
    exact absurd p.1.isLt (by simp only [BlockTower.snoc_J]; omega)
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' h
    simp only [restrictTo]
    split_ifs with hj
    · exact (hdep j).1 _ _ (snocAssignment_eq_of_agree T z zd h)
    · rfl
  · intro d d' h
    simp only [restrictTo]
    rw [(hdep j).2.1 _ _ (snocAssignment_eq_of_agree T z zd h), (hdep (T.numBlocks + 1)).2.1 _ _ (htop d d')]
  · intro d d' h
    simp only [restrictTo]
    rw [(hdep j).2.2.1 _ _ (snocAssignment_eq_of_agree T z zd h), (hdep (T.numBlocks + 1)).2.2.1 _ _ (htop d d')]
  · intro d d' h
    simp only [restrictTo]
    rw [(hdep j).2.2.2 _ _ (snocAssignment_eq_of_agree T z zd h), (hdep (T.numBlocks + 1)).2.2.2 _ _ (htop d d')]
  · intro j d
    simp only [restrictTo]
    split_ifs with hj
    · have := hO j (snocAssignment T z d zd)
      rwa [T.L_snoc_of_le z F j hj] at this
    · simp
  · intro j d e he
    simp only [restrictTo, Finset.mem_union] at he
    rcases he with he | he
    · split_ifs at he with hj
      · exact hE _ _ e he
      · simp at he
    · split_ifs at he with hj
      · exact hE _ _ e he
      · simp at he
  · intro j d e he
    simp only [restrictTo, Finset.mem_union] at he
    rcases he with he | he
    · split_ifs at he with hj
      · exact hEp _ _ e he
      · simp at he
    · split_ifs at he with hj
      · exact hEp _ _ e he
      · simp at he
  · intro j d
    simp only [restrictTo, Finset.coe_union]
    refine Set.union_subset ?_ ?_
    · split_ifs with hj
      · exact hcs _ _
      · simp
    · split_ifs with hj
      · exact hcs _ _
      · simp

theorem meets_of_restrictTo (Q : RequirementRules (T.snoc z)) (c : TowerChart F (T.snoc z))
    (h : (Q.restrictTo c.lastBlockData).Meets c.restrict)
    (htop : (↑(Q.required (T.numBlocks + 1) c.dataPairs) : Set Ω) ⊆ c.stageRing (T.numBlocks + 1)) : Q.Meets c := by
  intro j hj
  have hd := c.dat_eq_snocAssignment
  simp only [BlockTower.snoc_J] at hj
  rcases Nat.lt_or_ge j (T.numBlocks + 1) with hjJ | hjJ
  · have hjJ' : j ≤ T.numBlocks := Nat.lt_succ_iff.mp hjJ
    obtain ⟨h1, h2, h3, h4⟩ := h j hjJ'
    simp only [restrictTo, if_pos hjJ'] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hd, ← c.restrict_R_of_le j hjJ']; exact h1
    · intro e he; rw [hd] at he; exact h2 e (Finset.mem_union_left _ he)
    · intro e he; rw [hd] at he; exact h3 e (Finset.mem_union_left _ he)
    · rw [hd]; exact (Set.subset_union_left).trans (by simpa [Finset.coe_union] using h4)
  · have hj' : j = T.numBlocks + 1 := le_antisymm hj hjJ
    subst hj'
    obtain ⟨-, h2, h3, h4⟩ := h T.numBlocks le_rfl
    simp only [restrictTo, if_pos le_rfl, if_true] at h2 h3 h4
    refine ⟨htop, ?_, ?_, ?_⟩
    · intro e he; rw [hd] at he; exact h2 e (Finset.mem_union_right _ he)
    · intro e he; rw [hd] at he; exact h3 e (Finset.mem_union_right _ he)
    · rw [hd]; exact (Set.subset_union_right).trans (by simpa [Finset.coe_union] using h4)

variable {F : MonomialFrame K} {T : BlockTower Ω}

theorem union_isAdmissible {Q Q' : RequirementRules T} (h : Q.IsAdmissible F) (h' : Q'.IsAdmissible F) :
    (Q.union Q').IsAdmissible F := by
  obtain ⟨hd, hO, hE, hEp, hcs⟩ := h
  obtain ⟨hd', hO', hE', hEp', hcs'⟩ := h'
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' hh; simp only [union, (hd j).1 d d' hh, (hd' j).1 d d' hh]
  · intro d d' hh; simp only [union, (hd j).2.1 d d' hh, (hd' j).2.1 d d' hh]
  · intro d d' hh; simp only [union, (hd j).2.2.1 d d' hh, (hd' j).2.2.1 d d' hh]
  · intro d d' hh; simp only [union, (hd j).2.2.2 d d' hh, (hd' j).2.2.2 d d' hh]
  · intro j d; simp only [union, Finset.coe_union]; exact Set.union_subset (hO j d) (hO' j d)
  · intro j d e he; simp only [union, Finset.mem_union] at he
    exact he.elim (hE j d e) (hE' j d e)
  · intro j d e he; simp only [union, Finset.mem_union] at he
    exact he.elim (hEp j d e) (hEp' j d e)
  · intro j d; simp only [union, Finset.coe_union]; exact Set.union_subset (hcs j d) (hcs' j d)

theorem meets_union_left {Q Q' : RequirementRules T} {c : TowerChart F T} (h : (Q.union Q').Meets c) : Q.Meets c := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := h j hj
  simp only [union, Finset.coe_union, Finset.mem_union] at h1 h2 h3 h4
  exact ⟨Set.subset_union_left.trans h1, fun e he => h2 e (Or.inl he), fun e he => h3 e (Or.inl he),
    Set.subset_union_left.trans h4⟩

theorem meets_union_right {Q Q' : RequirementRules T} {c : TowerChart F T} (h : (Q.union Q').Meets c) :
    Q'.Meets c := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := h j hj
  simp only [union, Finset.coe_union, Finset.mem_union] at h1 h2 h3 h4
  exact ⟨Set.subset_union_right.trans h1, fun e he => h2 e (Or.inr he), fun e he => h3 e (Or.inr he),
    Set.subset_union_right.trans h4⟩

open Classical in

noncomputable def ofLatticeExponents (T : BlockTower Ω) (es : Finset ℝ) : RequirementRules T :=
  ⟨fun _ _ => ∅, fun j _ => if j = 0 then es else ∅, fun _ _ => ∅, fun _ _ => ∅⟩

theorem ofLatticeExponents_isAdmissible (es : Finset ℝ) (hes : ∀ e ∈ es, e ∈ divisibleValueGroup K) :
    (ofLatticeExponents T es).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro j d; simp [ofLatticeExponents]
  · intro j d e he
    simp only [ofLatticeExponents] at he
    split_ifs at he
    · exact hes e he
    · simp at he
  · intro j d e he; simp [ofLatticeExponents] at he
  · intro j d; simp [ofLatticeExponents]

theorem ofLatticeExponents_meets {es : Finset ℝ} {c : TowerChart F T} (h : (ofLatticeExponents T es).Meets c) :
    ∀ e ∈ es, e ∈ c.lattice := by
  intro e he
  have := (h 0 (Nat.zero_le _)).2.1 e
  simp only [ofLatticeExponents, if_true] at this
  exact this he

end Foliation.Curves.Local.ThickTowers.RequirementRules
