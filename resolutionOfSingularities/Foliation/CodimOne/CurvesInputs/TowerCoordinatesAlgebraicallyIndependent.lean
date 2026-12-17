import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.AlgebraicIndependenceOfFrame
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

section Generic

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω)

abbrev _root_.Foliation.CodimOne.CurvesInputs.TowerCoordinateIndex (j : ℕ) := (Fin F.valueRank ⊕ Fin F.residueTrdeg) ⊕ {p : T.Index // p.1.val < j}

def _root_.Foliation.CodimOne.CurvesInputs.towerCoordinates (j : ℕ) : CodimOne.CurvesInputs.TowerCoordinateIndex F T j → Ω := Sum.elim (Sum.elim F.valueCoord F.residueCoord) (fun p => T.elemAt p.1)

theorem _root_.Foliation.CodimOne.CurvesInputs.towerCoordinates_mem_L (j : ℕ) (x : CodimOne.CurvesInputs.TowerCoordinateIndex F T j) : CodimOne.CurvesInputs.towerCoordinates F T j x ∈ T.stageField F j := by
  rcases x with (i | i) | ⟨p, hp⟩
  · exact T.L_mono F (Nat.zero_le j) (le_relAlgClosure _ (x_mem_frameField i))
  · exact T.L_mono F (Nat.zero_le j) (le_relAlgClosure _ (t_mem_frameField i))
  · exact T.L_mono F hp (T.y_mem_L_succ F p.1 p.2)

def _root_.Foliation.CodimOne.CurvesInputs.towerCoordinateIndexSucc {j : ℕ} (hj : j < T.numBlocks) : Fin (T.blockLen ⟨j, hj⟩) ⊕ CodimOne.CurvesInputs.TowerCoordinateIndex F T j → CodimOne.CurvesInputs.TowerCoordinateIndex F T (j + 1)
  | .inl t => .inr ⟨⟨⟨j, hj⟩, t⟩, Nat.lt_succ_self j⟩
  | .inr (.inl i) => .inl i
  | .inr (.inr p) => .inr ⟨p.1, Nat.lt_succ_of_lt p.2⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.towerCoordinateIndexSucc_bijective {j : ℕ} (hj : j < T.numBlocks) : Function.Bijective (CodimOne.CurvesInputs.towerCoordinateIndexSucc F T hj) := by
  constructor
  · intro a b h
    rcases a with t | i | ⟨p, hp⟩ <;> rcases b with t' | i' | ⟨p', hp'⟩ <;>
      simp only [CodimOne.CurvesInputs.towerCoordinateIndexSucc, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Subtype.mk.injEq] at h ⊢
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

theorem _root_.Foliation.CodimOne.CurvesInputs.towerCoordinates_comp_towerCoordinateIndexSucc {j : ℕ} (hj : j < T.numBlocks) :
    CodimOne.CurvesInputs.towerCoordinates F T (j + 1) ∘ CodimOne.CurvesInputs.towerCoordinateIndexSucc F T hj = Sum.elim (T.generator ⟨j, hj⟩) (CodimOne.CurvesInputs.towerCoordinates F T j) := by
  funext x
  rcases x with t | i | ⟨p, hp⟩ <;> rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraicIndependent_towerCoordinates (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) :
    ∀ j ≤ T.numBlocks, AlgebraicIndependent k (CodimOne.CurvesInputs.towerCoordinates F T j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have : IsEmpty {p : T.Index // p.1.val < 0} := ⟨fun ⟨_, hp⟩ => Nat.not_lt_zero _ hp⟩
    let e : CodimOne.CurvesInputs.TowerCoordinateIndex F T 0 ≃ Fin F.valueRank ⊕ Fin F.residueTrdeg := Equiv.sumEmpty _ _
    have he : CodimOne.CurvesInputs.towerCoordinates F T 0 = Sum.elim F.valueCoord F.residueCoord ∘ e := by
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
    have hrange : Set.range (CodimOne.CurvesInputs.towerCoordinates F T j) ⊆ Set.range (algebraMap (T.stageField F j) Ω) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, CodimOne.CurvesInputs.towerCoordinates_mem_L F T j x⟩, rfl⟩
    have H := IH.sumElim_of_tower hrange hy
    have H2 : AlgebraicIndependent k (CodimOne.CurvesInputs.towerCoordinates F T (j + 1) ∘ CodimOne.CurvesInputs.towerCoordinateIndexSucc F T hj) := by
      rw [CodimOne.CurvesInputs.towerCoordinates_comp_towerCoordinateIndexSucc F T hj]; exact H
    exact (algebraicIndependent_equiv (Equiv.ofBijective _ (CodimOne.CurvesInputs.towerCoordinateIndexSucc_bijective F T hj))).1 H2

theorem _root_.Foliation.CodimOne.CurvesInputs.range_towerCoordinates_mono {j j' : ℕ} (h : j ≤ j') :
    Set.range (CodimOne.CurvesInputs.towerCoordinates F T j) ⊆ Set.range (CodimOne.CurvesInputs.towerCoordinates F T j') := by
  rintro _ ⟨x, rfl⟩
  rcases x with i | ⟨p, hp⟩
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr ⟨p, lt_of_lt_of_le hp h⟩, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.l_le_relAlgClosure_adjoin_towerCoordinates :
    ∀ j, T.stageField F j ≤ relAlgClosure (IntermediateField.adjoin k (Set.range (CodimOne.CurvesInputs.towerCoordinates F T j))) := by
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
    have hmono : relAlgClosure (IntermediateField.adjoin k (Set.range (CodimOne.CurvesInputs.towerCoordinates F T j))) ≤
        relAlgClosure (IntermediateField.adjoin k (Set.range (CodimOne.CurvesInputs.towerCoordinates F T (j + 1)))) :=
      relAlgClosure_mono (IntermediateField.adjoin.mono _ _ _ (CodimOne.CurvesInputs.range_towerCoordinates_mono F T (Nat.le_succ j)))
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

def towerCoordinateIndexEquiv' (S : StrictHenselianSetting k Ω E) : S.CoordIndex ≃ CodimOne.CurvesInputs.TowerCoordinateIndex S.frame S.extendedTower S.extendedTower.numBlocks where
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

theorem towerCoordinates_comp_towerCoordinateIndexEquiv' (S : StrictHenselianSetting k Ω E) : CodimOne.CurvesInputs.towerCoordinates S.frame S.extendedTower S.extendedTower.numBlocks ∘ S.towerCoordinateIndexEquiv' = S.residueCoord := by
  funext x
  rcases x with i | j | p <;> rfl

theorem isMonomialFrame_of_isStdRg (hS : S.IsStandardRings) : S.frame.IsMonomialFrame := hS.frame_standard.2

theorem isTower_of_isStdRg (hS : S.IsStandardRings) : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1

theorem tower_top_eq_Ka_of_isStdRg (hS : S.IsStandardRings) : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2

theorem algebraicIndependent_residueCoord_of_isStdRg (hS : S.IsStandardRings) : AlgebraicIndependent k S.residueCoord := by
  rw [← towerCoordinates_comp_towerCoordinateIndexEquiv' S]
  exact (algebraicIndependent_equiv S.towerCoordinateIndexEquiv').2
    (CodimOne.CurvesInputs.algebraicIndependent_towerCoordinates S.frame S.extendedTower (isMonomialFrame_of_isStdRg hS) (isTower_of_isStdRg hS) S.extendedTower.numBlocks le_rfl)

theorem range_residueCoord_eq_range_towerCoordinates (S : StrictHenselianSetting k Ω E) :
    Set.range S.residueCoord = Set.range (CodimOne.CurvesInputs.towerCoordinates S.frame S.extendedTower S.extendedTower.numBlocks) := by
  rw [← towerCoordinates_comp_towerCoordinateIndexEquiv' S, Set.range_comp, S.towerCoordinateIndexEquiv'.surjective.range_eq, Set.image_univ]

theorem ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg (hS : S.IsStandardRings) :
    algClosureInCompletion S.residueField ≤ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) := by
  rw [← tower_top_eq_Ka_of_isStdRg hS, range_residueCoord_eq_range_towerCoordinates]
  exact CodimOne.CurvesInputs.l_le_relAlgClosure_adjoin_towerCoordinates S.frame S.extendedTower S.extendedTower.numBlocks

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
