import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.AlgebraicIndependenceOfFrame

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

section Generic

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω)

abbrev TowerCoordIndex (j : ℕ) := (Fin F.valueRank ⊕ Fin F.residueTrdeg) ⊕ {p : T.Index // p.1.val < j}

def towerCoord (j : ℕ) : TowerCoordIndex F T j → Ω := Sum.elim (Sum.elim F.valueCoord F.residueCoord) (fun p => T.elemAt p.1)

theorem towerCoord_mem_L (j : ℕ) (x : TowerCoordIndex F T j) : towerCoord F T j x ∈ T.stageField F j := by
  rcases x with (i | i) | ⟨p, hp⟩
  · exact T.L_mono F (Nat.zero_le j) (le_relAlgClosure _ (x_mem_frameField i))
  · exact T.L_mono F (Nat.zero_le j) (le_relAlgClosure _ (t_mem_frameField i))
  · exact T.L_mono F hp (T.y_mem_L_succ F p.1 p.2)

def towerCoordIndexSucc {j : ℕ} (hj : j < T.numBlocks) : Fin (T.blockLen ⟨j, hj⟩) ⊕ TowerCoordIndex F T j → TowerCoordIndex F T (j + 1)
  | .inl t => .inr ⟨⟨⟨j, hj⟩, t⟩, Nat.lt_succ_self j⟩
  | .inr (.inl i) => .inl i
  | .inr (.inr p) => .inr ⟨p.1, Nat.lt_succ_of_lt p.2⟩

theorem towerCoordIndexSucc_bijective {j : ℕ} (hj : j < T.numBlocks) : Function.Bijective (towerCoordIndexSucc F T hj) := by
  constructor
  · intro a b h
    rcases a with t | i | ⟨p, hp⟩ <;> rcases b with t' | i' | ⟨p', hp'⟩ <;>
      simp only [towerCoordIndexSucc, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Subtype.mk.injEq] at h ⊢
    all_goals first
      | exact h
      | (subst h; rfl)
      | (rw [Sigma.mk.inj_iff] at h; exact eq_of_heq h.2)
      | (subst h; exact absurd hp' (lt_irrefl _))
      | (subst h; exact absurd hp (lt_irrefl _))
  · rintro (i | ⟨p, hp⟩)
    · exact ⟨.inr (.inl i), rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | hp'
      · exact ⟨.inr (.inr ⟨p, hp'⟩), rfl⟩
      · obtain ⟨⟨i, hi⟩, t⟩ := p
        simp only at hp'
        subst hp'
        exact ⟨.inl t, rfl⟩

theorem towerCoord_comp_towerCoordIndexSucc {j : ℕ} (hj : j < T.numBlocks) :
    towerCoord F T (j + 1) ∘ towerCoordIndexSucc F T hj = Sum.elim (T.generator ⟨j, hj⟩) (towerCoord F T j) := by
  funext x
  rcases x with t | i | ⟨p, hp⟩ <;> rfl

theorem algebraicIndependent_towerCoord (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) :
    ∀ j ≤ T.numBlocks, AlgebraicIndependent k (towerCoord F T j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : IsEmpty {p : T.Index // p.1.val < 0} := ⟨fun ⟨_, hp⟩ => Nat.not_lt_zero _ hp⟩
    let e : TowerCoordIndex F T 0 ≃ Fin F.valueRank ⊕ Fin F.residueTrdeg := Equiv.sumEmpty _ _
    have he : towerCoord F T 0 = Sum.elim F.valueCoord F.residueCoord ∘ e := by
      funext x
      rcases x with i | ⟨p, hp⟩
      · rfl
      · exact absurd hp (Nat.not_lt_zero _)
    rw [he]
    exact (algebraicIndependent_equiv e).2 (algebraicIndependent_x_t hF)
  | succ j ih =>
    intro hj1
    have hj : j < T.numBlocks := hj1
    have IH := ih hj.le
    have hy : AlgebraicIndependent (T.stageField F j) (T.generator ⟨j, hj⟩) := (hT ⟨j, hj⟩).2.2.1
    have hrange : Set.range (towerCoord F T j) ⊆ Set.range (algebraMap (T.stageField F j) Ω) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, towerCoord_mem_L F T j x⟩, rfl⟩
    have H := IH.sumElim_of_tower hrange hy
    have H2 : AlgebraicIndependent k (towerCoord F T (j + 1) ∘ towerCoordIndexSucc F T hj) := by
      rw [towerCoord_comp_towerCoordIndexSucc F T hj]; exact H
    exact (algebraicIndependent_equiv (Equiv.ofBijective _ (towerCoordIndexSucc_bijective F T hj))).1 H2

theorem range_towerCoord_mono {j j' : ℕ} (h : j ≤ j') :
    Set.range (towerCoord F T j) ⊆ Set.range (towerCoord F T j') := by
  rintro _ ⟨x, rfl⟩
  rcases x with i | ⟨p, hp⟩
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr ⟨p, lt_of_lt_of_le hp h⟩, rfl⟩

theorem L_le_relAlgClosure_adjoin_towerCoord :
    ∀ j, T.stageField F j ≤ relAlgClosure (IntermediateField.adjoin k (Set.range (towerCoord F T j))) := by
  intro j
  induction j with
  | zero =>
    apply relAlgClosure_mono
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inl i), rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨.inl (.inr i), rfl⟩
  | succ j ih =>
    have hmono : relAlgClosure (IntermediateField.adjoin k (Set.range (towerCoord F T j))) ≤
        relAlgClosure (IntermediateField.adjoin k (Set.range (towerCoord F T (j + 1)))) :=
      relAlgClosure_mono (IntermediateField.adjoin.mono _ _ _ (range_towerCoord_mono F T (Nat.le_succ j)))
    by_cases hj : j < T.numBlocks
    · rw [T.L_succ_of_lt F hj]
      apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (ih.trans hmono) ?_
      rintro _ ⟨t, rfl⟩
      apply le_relAlgClosure
      exact IntermediateField.subset_adjoin _ _ ⟨.inr ⟨⟨⟨j, hj⟩, t⟩, Nat.lt_succ_self j⟩, rfl⟩
    · rw [T.L_succ_of_not_lt F hj]
      exact ih.trans hmono

end Generic

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

def coordIndexEquiv (S : StrictHenselianSetting k Ω E) : S.CoordIndex ≃ TowerCoordIndex S.frame S.extendedTower S.extendedTower.numBlocks where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr p) => .inr ⟨p, p.1.isLt⟩
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (.inl j)
    | .inr p => .inr (.inr p.1)
  left_inv x := by rcases x with i | j | p <;> rfl
  right_inv x := by rcases x with (i | j) | p <;> rfl

theorem towerCoord_comp_coordIndexEquiv (S : StrictHenselianSetting k Ω E) : towerCoord S.frame S.extendedTower S.extendedTower.numBlocks ∘ S.coordIndexEquiv = S.residueCoord := by
  funext x
  rcases x with i | j | p <;> rfl

theorem isMonomialFrame_Fr (hS : S.IsStandard) : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem isTower_T' (hS : S.IsStandard) : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem L_top_T'_eq_Ka (hS : S.IsStandard) : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

theorem algebraicIndependent_residueCoord (hS : S.IsStandard) : AlgebraicIndependent k S.residueCoord := by
  rw [← towerCoord_comp_coordIndexEquiv S]
  exact (algebraicIndependent_equiv S.coordIndexEquiv).2
    (algebraicIndependent_towerCoord S.frame S.extendedTower (isMonomialFrame_Fr hS) (StrictHenselianSetting.isTower_T' hS) S.extendedTower.numBlocks le_rfl)

theorem range_residueCoord_eq_range_towerCoord (S : StrictHenselianSetting k Ω E) :
    Set.range S.residueCoord = Set.range (towerCoord S.frame S.extendedTower S.extendedTower.numBlocks) := by
  rw [← towerCoord_comp_coordIndexEquiv S, Set.range_comp, S.coordIndexEquiv.surjective.range_eq, Set.image_univ]

theorem Ka_le_relAlgClosure_residueCoord (hS : S.IsStandard) :
    algClosureInCompletion S.residueField ≤ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) := by
  rw [← L_top_T'_eq_Ka hS, range_residueCoord_eq_range_towerCoord]
  exact L_le_relAlgClosure_adjoin_towerCoord S.frame S.extendedTower S.extendedTower.numBlocks

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
