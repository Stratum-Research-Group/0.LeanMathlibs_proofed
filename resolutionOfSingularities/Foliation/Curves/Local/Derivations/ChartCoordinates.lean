import Foliation.Curves.Local.Derivations.ChartRingTowerBasics
import Foliation.Curves.Local.Derivations.HenselisedBlockRing
import Foliation.Curves.Local.Derivations.ResidueFieldLift

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

abbrev ChartCoordIndex (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) := Fin F.valueRank ⊕ {p : T.Index // p.1.val < j}

theorem isBaseField_L_of_isTower (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) (j : ℕ) : IsBaseField F (T.stageField F j) := by
  refine ⟨?_, T.L_mono F (Nat.zero_le j), T.L_le_Ka hF hT j⟩
  induction j with
  | zero => exact relAlgClosure_relAlgClosure _
  | succ j ih =>
    by_cases hj : j < T.numBlocks
    · rw [T.L_succ_of_lt F hj]; exact relAlgClosure_relAlgClosure _
    · rw [T.L_succ_of_not_lt F hj]; exact ih

namespace TowerChart

variable (c : TowerChart F T)

noncomputable def coordinates (j : ℕ) : ChartCoordIndex F T j → Ω := Sum.elim c.monomial (fun p => c.normalizedCoord p.1)

def lowerBlockCoordSet (j : ℕ) : Set Ω := {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v}

theorem range_coordinates (j : ℕ) : Set.range (c.coordinates j) = Set.range c.monomial ∪ c.lowerBlockCoordSet j := by
  ext v
  constructor
  · rintro ⟨i | ⟨p, hp⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨p, hp⟩, rfl⟩

theorem lowerBlockCoordSet_zero : c.lowerBlockCoordSet 0 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hp, _⟩ => Nat.not_lt_zero _ hp

theorem lowerBlockCoordSet_succ {j : ℕ} (hj : j < T.numBlocks) :
    c.lowerBlockCoordSet (j + 1) = c.lowerBlockCoordSet j ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact Or.inl ⟨p, hp, rfl⟩
    · obtain ⟨⟨i, hi⟩, t⟩ := p
      simp only at hp
      subst hp
      exact Or.inr ⟨t, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
    · exact ⟨_, Nat.lt_succ_self j, rfl⟩

theorem u_mem_L (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (p : T.Index) : c.normalizedCoord p ∈ T.stageField F (p.1.val + 1) := by
  have := u_mem_relAlgClosureAdjoin hF (T.L_mono F (Nat.zero_le p.1.val)) (hc.isBlockData p.1) p.2
  rw [T.L_succ_of_lt F p.1.isLt]
  exact this

theorem norm_u_lt_one (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (p : T.Index) : ‖c.normalizedCoord p‖ < 1 :=
  Derivations.norm_u_lt_one hF (hc.isBlockData p.1) p.2

theorem norm_le_one_of_mem_kap (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.residueField) : ‖a‖ ≤ 1 := by
  by_cases h0 : a = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · exact (isTrivialNormOn_residueCoordAlgClosure hF a (hc.isBaseChart.residueField_le ha) h0).le

theorem norm_eq_one_of_mem_kap (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) {a : Ω} (ha : a ∈ c.residueField) (h0 : a ≠ 0) :
    ‖a‖ = 1 :=
  isTrivialNormOn_residueCoordAlgClosure hF a (hc.isBaseChart.residueField_le ha) h0

theorem norm_generators_le_one (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) :
    ∀ s ∈ (c.residueField : Set Ω) ∪ Set.range c.monomial ∪ c.lowerBlockCoordSet j, ‖s‖ ≤ 1 := by
  rintro s ((hs | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
  · exact c.norm_le_one_of_mem_kap hF hc hs
  · exact (c.norm_xp_lt hF hc.isBaseChart i).le
  · exact (c.norm_u_lt_one hF hc p).le

theorem kap_le_L (hc : c.IsTowerChart) (j : ℕ) : c.residueField ≤ T.stageField F j :=
  hc.isBaseChart.residueField_le.trans (residueCoordAlgClosure_le_frameFieldAlgClosure.trans (T.L_mono F (Nat.zero_le j)))

theorem coordinates_mem_L (hF : F.IsMonomialFrame) (hc : c.IsTowerChart) (j : ℕ) (x : ChartCoordIndex F T j) :
    c.coordinates j x ∈ T.stageField F j := by
  rcases x with i | ⟨p, hp⟩
  · exact T.L_mono F (Nat.zero_le j) (xpow_mem_frameFieldAlgClosure hF (hc.isBaseChart.exponent_mem i))
  · exact T.L_mono F hp (c.u_mem_L hF hc p)

def succCoordIndex {j : ℕ} (hj : j < T.numBlocks) : Fin (T.blockLen ⟨j, hj⟩) ⊕ ChartCoordIndex F T j → ChartCoordIndex F T (j + 1)
  | .inl t => .inr ⟨⟨⟨j, hj⟩, t⟩, Nat.lt_succ_self j⟩
  | .inr (.inl i) => .inl i
  | .inr (.inr p) => .inr ⟨p.1, Nat.lt_succ_of_lt p.2⟩

theorem succCoordIndex_bijective {j : ℕ} (hj : j < T.numBlocks) :
    Function.Bijective (succCoordIndex (F := F) (T := T) hj) := by
  constructor
  · intro a b h
    rcases a with t | i | ⟨p, hp⟩ <;> rcases b with t' | i' | ⟨p', hp'⟩ <;>
      simp only [succCoordIndex, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Subtype.mk.injEq] at h ⊢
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

theorem coordinates_comp_succCoordIndex {j : ℕ} (hj : j < T.numBlocks) :
    c.coordinates (j + 1) ∘ succCoordIndex hj = Sum.elim (fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩) (c.coordinates j) := by
  funext x
  rcases x with t | i | ⟨p, hp⟩ <;> rfl

theorem algebraicIndependent_coordinates (h : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    ∀ j ≤ T.numBlocks, AlgebraicIndependent c.residueField (c.coordinates j) := by
  have hF := h.2
  intro j
  induction j with
  | zero =>
    intro _
    haveI : IsEmpty {p : T.Index // p.1.val < 0} := ⟨fun ⟨_, hp⟩ => Nat.not_lt_zero _ hp⟩
    let e : ChartCoordIndex F T 0 ≃ Fin F.valueRank := Equiv.sumEmpty _ _
    have he : c.coordinates 0 = c.monomial ∘ e := by
      funext x
      rcases x with i | ⟨p, hp⟩
      · rfl
      · exact absurd hp (Nat.not_lt_zero _)
    rw [he]
    exact (algebraicIndependent_equiv e).2 (algebraicIndependent_xp h hL1 c.toBaseChart hc.isBaseChart)
  | succ j ih =>
    intro hj1
    have hj : j < T.numBlocks := hj1
    have IH := ih hj.le
    have hy0 := algebraicIndependent_u hF (T.L_mono F (Nat.zero_le j) : frameFieldAlgClosure F ≤ T.stageField F j)
      (hT ⟨j, hj⟩).2.2.1 (hc.isBlockData ⟨j, hj⟩)
    have hy : AlgebraicIndependent (T.stageField F j) (fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩) := hy0
    letI : Algebra c.residueField (T.stageField F j) :=
      (IntermediateField.inclusion (c.kap_le_L hc j)).toRingHom.toAlgebra
    haveI : IsScalarTower c.residueField (T.stageField F j) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hrange : Set.range (c.coordinates j) ⊆ Set.range (algebraMap (T.stageField F j) Ω) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨_, c.coordinates_mem_L hF hc j x⟩, rfl⟩
    have H := IH.sumElim_of_tower hrange hy
    have H2 : AlgebraicIndependent c.residueField (c.coordinates (j + 1) ∘ succCoordIndex hj) := by
      rw [c.coordinates_comp_succCoordIndex hj]; exact H
    exact (algebraicIndependent_equiv (Equiv.ofBijective _ (succCoordIndex_bijective hj))).1 H2

theorem R_eq_henselizationIn (h : IsStandardFramedSetup K F) (hE2e : HenselizationInUnionAbsorbs K) (hc : c.IsTowerChart) :
    ∀ j ≤ T.numBlocks, c.stageRing j = henselizationIn k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪ c.lowerBlockCoordSet j) := by
  have hF := h.2
  intro j
  induction j with
  | zero =>
    intro _
    rw [c.lowerBlockCoordSet_zero, Set.union_empty]
    rfl
  | succ j ih =>
    intro hj1
    have hj : j < T.numBlocks := hj1
    rw [c.R_succ_of_lt hj, ih hj.le,
      hE2e h.1 _ _ (c.norm_generators_le_one hF hc j) (by rintro _ ⟨t, rfl⟩; exact c.norm_u_lt_one hF hc _),
      c.lowerBlockCoordSet_succ hj, Set.union_assoc _ (c.lowerBlockCoordSet j)]

end TowerChart

end Foliation.Curves.Local.Derivations
