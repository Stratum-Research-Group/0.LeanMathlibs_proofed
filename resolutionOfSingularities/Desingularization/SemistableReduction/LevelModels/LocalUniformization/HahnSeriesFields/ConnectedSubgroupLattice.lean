import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ConnectedSubgroup

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace ConnectedSubgroup
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {H : Subgroup G}

lemma isConnectedSubgroup_bot (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) : IsConnectedSubgroup Γ M (⊥ : Subgroup G) :=
  ⟨_, 1, isFiniteRankFlat_closure (.empty M),
    (connectedSubgroup_eq_bot hG hF (leastSupport_one_subset (isFiniteRankFlat_closure (.empty M)))).symm⟩

lemma isConnectedSubgroup_sup (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (h : IsConnectedSubgroup Γ M H) {K : Subgroup G}
    (h' : IsConnectedSubgroup Γ M K) : IsConnectedSubgroup Γ M (H ⊔ K) := by
  have hE := hG.ground
  obtain ⟨B, hB, o, o'⟩ := exists_isConnectedOver_of_two hG hF h h'
  have fB := hB.isRkFinite
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  obtain ⟨y₀, hy₀⟩ := o'.exists_isGenericOver hG hF hB
  have fx := isRkFinite_leastSupport hG hF x
  obtain ⟨y, hy₁, i⟩ := exists_mem_typeOrbit_isIndepOver hG hF fB fx y₀
  have hy := o'.isGenericOver_of_mem_typeOrbit hG hF hB hy₀ hy₁
  have fy := isRkFinite_leastSupport hG hF y
  have h1 : H ≤ connectedSubgroup Γ B (x * y) := by
    have b := isFiniteRankFlat_closure (fB.union fy)
    have s : B ⊆ M.closure (B ∪ leastSupport Γ M y) := subset_closure_of_subset hE subset_union_left
    rw [← (o.mono hG hF hB b s).connectedSubgroup_eq hG hF b (isGenericOver_closure_union_of_isIndepOver hG hF fB fy hx i.symm)]
    refine connectedSubgroup_le_of_forall_mul_inv_mem ?_
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    have := mul_inv_mem_connectedSubgroup (g := x * y) ⟨σ, mem_fixingSubgroup_of_subset hσ s, rfl⟩ ⟨τ, mem_fixingSubgroup_of_subset hτ s, rfl⟩
    rw [smul_mul', smul_mul', smul_eq_self_of_leastSupport_subset hG hF hσ (subset_closure_of_subset hE subset_union_right),
      smul_eq_self_of_leastSupport_subset hG hF hτ (subset_closure_of_subset hE subset_union_right)] at this
    simpa [mul_assoc] using this
  have h2 : K ≤ connectedSubgroup Γ B (x * y) := by
    have b := isFiniteRankFlat_closure (fB.union fx)
    have s : B ⊆ M.closure (B ∪ leastSupport Γ M x) := subset_closure_of_subset hE subset_union_left
    rw [← (o'.mono hG hF hB b s).connectedSubgroup_eq hG hF b (isGenericOver_closure_union_of_isIndepOver hG hF fB fx hy i)]
    refine connectedSubgroup_le_of_forall_mul_inv_mem ?_
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    have := mul_inv_mem_connectedSubgroup (g := x * y) ⟨σ, mem_fixingSubgroup_of_subset hσ s, rfl⟩ ⟨τ, mem_fixingSubgroup_of_subset hτ s, rfl⟩
    rw [smul_mul', smul_mul', smul_eq_self_of_leastSupport_subset hG hF (y := x) hσ (subset_closure_of_subset hE subset_union_right),
      smul_eq_self_of_leastSupport_subset hG hF (y := x) hτ (subset_closure_of_subset hE subset_union_right)] at this
    have := mul_mem (mul_mem (inv_mem (h1 hx.1)) this) (h1 hx.1)
    simpa [mul_assoc] using this
  refine ⟨B, x * y, hB, le_antisymm (sup_le h1 h2) (connectedSubgroup_le_of_forall_mul_inv_mem ?_)⟩
  have key : ∀ z ∈ typeOrbit Γ B (x * y), z ∈ H ⊔ K := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [smul_mul']
    exact Subgroup.mul_mem_sup (o.smul_mem hσ hx.1) (o'.smul_mem hσ hy.1)
  exact fun a ha b hb => mul_mem (key a ha) (inv_mem (key b hb))

lemma isConnectedSubgroup_sSup_of_finite (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {T : Set (Subgroup G)}
    (hT : T.Finite) (h : ∀ H ∈ T, IsConnectedSubgroup Γ M H) : IsConnectedSubgroup Γ M (sSup T) := by
  induction T, hT using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact isConnectedSubgroup_bot hG hF
  | insert _ _ ih =>
    rw [sSup_insert]
    exact isConnectedSubgroup_sup hG hF (h _ (mem_insert _ _)) (ih fun H hH => h H (mem_insert_of_mem _ hH))

end ConnectedSubgroup

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup

universe u v w

theorem connectedSubgroupSupClosed : ConnectedSubgroupSupClosed.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF S hS
  obtain ⟨_, ⟨T, hT, fT, rfl⟩, hm⟩ := exists_maximal_isConnectedSubgroup hG hF
    (S := {K | ∃ T ⊆ S, T.Finite ∧ sSup T = K})
    (by rintro _ ⟨T, hT, fT, rfl⟩; exact isConnectedSubgroup_sSup_of_finite hG hF fT fun H hH => hS H (hT hH))
    ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
  have e : sSup T = sSup S := by
    refine le_antisymm (sSup_le_sSup hT) (sSup_le fun H hH => ?_)
    rw [hm _ ⟨insert H T, insert_subset hH hT, fT.insert H, rfl⟩
      (sSup_le_sSup (subset_insert _ _))]
    exact le_sSup (mem_insert _ _)
  exact ⟨e ▸ isConnectedSubgroup_sSup_of_finite hG hF fT fun H hH => hS H (hT hH), T, hT, fT, e⟩

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
