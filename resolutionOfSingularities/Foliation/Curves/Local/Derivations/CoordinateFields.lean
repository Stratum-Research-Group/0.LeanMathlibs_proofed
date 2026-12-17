import Foliation.Curves.Local.Derivations.TaylorFormula

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable (c : TowerChart F T)

noncomputable def coordField (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.residueCoord ∪ Set.range c.monomial ∪ {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v})

theorem coordField_mono {j j' : ℕ} (h : j ≤ j') : c.coordField j ≤ c.coordField j' := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro v ((hv | hv) | ⟨p, hp, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl hv))
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hv))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, by omega, rfl⟩)

variable {c}

theorem xpow_mem_coordField (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) {γ : ℝ} (hγ : γ ∈ c.lattice) (j : ℕ) :
    F.valuePow γ ∈ c.coordField j := by
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat hF hb hγ
  have hx : ∀ i, c.monomial i ∈ c.coordField j := fun i =>
    IntermediateField.subset_adjoin k _ (Or.inl (Or.inr ⟨i, rfl⟩))
  rw [he]
  exact prod_mem fun i _ => zpow_mem (hx i) _

theorem L_le_relAlgClosure_coordField (hs : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) :
    ∀ j ≤ T.numBlocks, T.stageField F j ≤ relAlgClosure (c.coordField j) := by
  have hF := hs.2
  have hb := hc.isBaseChart
  intro j
  induction j with
  | zero =>
    intro _
    apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
    refine le_trans ?_ (le_relAlgClosure _)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← hF.valuePow_valueCoord i]; exact xpow_mem_coordField hF hb (hb.addValReal_valueCoord_mem_lattice i) 0
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩))
  | succ j ih =>
    intro hj1
    have hj : j < T.numBlocks := hj1
    rw [T.L_succ_of_lt F hj]
    apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
    apply IntermediateField.adjoin_le_iff.mpr
    rintro v (hv | ⟨t, rfl⟩)
    · exact relAlgClosure_mono (c.coordField_mono (Nat.le_succ j)) (ih hj.le hv)
    · set p : T.Index := ⟨⟨j, hj⟩, t⟩
      have hd := hc.isBlockData ⟨j, hj⟩ t
      have hrho : c.radius p ∈ c.lattice := hc.radius_mem_lattice p
      have hxne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ hd.2.1
      have hy : T.generator ⟨j, hj⟩ t = c.center p + F.valuePow (c.radius p) * c.normalizedCoord p := by
        unfold normalizedCoord; rw [mul_div_cancel₀ _ hxne]; simp [BlockTower.elemAt, p]
      rw [hy]
      refine add_mem ?_ (mul_mem ?_ ?_)
      · have ha : c.center p ∈ T.stageField F j := (towerFieldsBasicFacts K F hs).2.2.2.2 T hT c hc p |>.1
        exact relAlgClosure_mono (c.coordField_mono (Nat.le_succ j)) (ih hj.le ha)
      · exact le_relAlgClosure _ (xpow_mem_coordField hF hb hrho _)
      · exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, Nat.lt_succ_self j, rfl⟩))

end TowerChart

end Foliation.Curves.Local.Derivations
