import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TypeStabilizer

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace ConnectedSubgroup
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B D : Set κ} {H : Subgroup G}

variable (Γ) in
def IsConnectedOver (A : Set κ) (H : Subgroup G) : Prop := ∃ g, H = connectedSubgroup Γ A g

lemma IsConnectedOver.exists_isGenericOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H) :
    ∃ x, IsGenericOver Γ M A H x := by
  obtain ⟨g, rfl⟩ := h
  exact ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 A hA subset_rfl).1

lemma IsConnectedOver.relRank_le_genericDim (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    {x : G} (hx : x ∈ H) : relRank Γ M A x ≤ genericDim Γ M H := by
  obtain ⟨g, rfl⟩ := h
  exact ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 A hA subset_rfl).2.1 x hx

lemma IsConnectedOver.mem_typeOrbit_of_isGenericOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    {x y : G} (hx : IsGenericOver Γ M A H x) (hy : IsGenericOver Γ M A H y) : y ∈ typeOrbit Γ A x := by
  obtain ⟨g, rfl⟩ := h
  exact ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 A hA subset_rfl).2.2.1 x y hx hy

lemma IsConnectedOver.connectedSubgroup_eq (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    {x : G} (hx : IsGenericOver Γ M A H x) : connectedSubgroup Γ A x = H := by
  obtain ⟨g, rfl⟩ := h
  exact ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 A hA subset_rfl).2.2.2.1 x hx

lemma IsConnectedOver.exists_eq_mul_inv (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    {x : G} (hx : x ∈ H) : ∃ y z, IsGenericOver Γ M A H y ∧ IsGenericOver Γ M A H z ∧ x = y * z⁻¹ := by
  obtain ⟨g, rfl⟩ := h
  exact ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 A hA subset_rfl).2.2.2.2.1 x hx

lemma IsConnectedOver.mono (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    (hB : IsFiniteRankFlat M B) (hAB : A ⊆ B) : IsConnectedOver Γ B H := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨⟨x, hx⟩, -, -, h4, -⟩ := (genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 B hB hAB
  exact ⟨x, (h4 x hx).symm⟩

lemma connectedSubgroup_eq_of_isIndepOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (hB : IsFiniteRankFlat M B)
    (hAB : A ⊆ B) {g : G} (i : IsIndepOver M (leastSupport Γ M g) A B) : connectedSubgroup Γ B g = connectedSubgroup Γ A g :=
  ((genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).2 B hB hAB).2.2.2.2.2 g (mem_typeOrbit_self _ _) i

lemma IsConnectedOver.smul_mem (h : IsConnectedOver Γ A H) {σ : Γ} (hσ : σ ∈ fixingSubgroup Γ A) {x : G}
    (hx : x ∈ H) : σ • x ∈ H := by
  obtain ⟨g, rfl⟩ := h
  exact smul_mem_connectedSubgroup hσ hx

lemma IsConnectedOver.isGenericOver_of_mem_typeOrbit (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    {x y : G} (hx : IsGenericOver Γ M A H x) (hy : y ∈ typeOrbit Γ A x) : IsGenericOver Γ M A H y := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := hy
    exact h.smul_mem hσ hx.1
  · rw [← cast_natRelRank hG hF hA.isRkFinite, natRelRank_eq_of_mem_typeOrbit hG hy, cast_natRelRank hG hF hA.isRkFinite, hx.2]

lemma IsConnectedOver.isGenericOver_of_superset (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (h : IsConnectedOver Γ A H)
    (fB : M.IsRkFinite B) (hAB : A ⊆ B) {x : G} (hx : IsGenericOver Γ M B H x) : IsGenericOver Γ M A H x :=
  ⟨hx.1, le_antisymm (h.relRank_le_genericDim hG hF hA hx.1) (hx.2 ▸ relRank_le_of_subset hG hF fB hAB x)⟩

lemma isGenericOver_closure_union_of_isIndepOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fA : M.IsRkFinite A)
    (hDRkFinite : M.IsRkFinite D) {x : G} (hx : IsGenericOver Γ M A H x) (i : IsIndepOver M (leastSupport Γ M x) A D) :
    IsGenericOver Γ M (M.closure (A ∪ D)) H x := by
  refine ⟨hx.1, ?_⟩
  rw [← hx.2, ← cast_natRelRank hG hF fA, ← cast_natRelRank hG hF (fA.union hDRkFinite).closure,
    ← (isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA hDRkFinite x).1 i, natRelRank, natRelRank, relativeRank_closure_right]

lemma isIndepOver_of_isGenericOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fA : M.IsRkFinite A)
    (fB : M.IsRkFinite B) (hAB : A ⊆ B) {x : G} (hx : IsGenericOver Γ M A H x) (hx' : IsGenericOver Γ M B H x) :
    IsIndepOver M (leastSupport Γ M x) A B := by
  rw [isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA fB, union_eq_self_of_subset_left hAB]
  have := hx'.2.trans hx.2.symm
  rw [← cast_natRelRank hG hF fA, ← cast_natRelRank hG hF fB] at this
  exact_mod_cast this

lemma exists_isConnectedOver_superset (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (h : IsConnectedSubgroup Γ M H)
    (hDRkFinite : M.IsRkFinite D) : ∃ B, IsFiniteRankFlat M B ∧ D ⊆ B ∧ IsConnectedOver Γ B H := by
  obtain ⟨A, g, hA, e⟩ := h
  have b := isFiniteRankFlat_closure (hA.isRkFinite.union hDRkFinite)
  exact ⟨_, b, subset_closure_of_subset hG.ground subset_union_right,
    IsConnectedOver.mono hG hF hA ⟨g, e⟩ b (subset_closure_of_subset hG.ground subset_union_left)⟩

lemma exists_isConnectedOver_of_two (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (h : IsConnectedSubgroup Γ M H) {H' : Subgroup G}
    (h' : IsConnectedSubgroup Γ M H') : ∃ B, IsFiniteRankFlat M B ∧ IsConnectedOver Γ B H ∧ IsConnectedOver Γ B H' := by
  obtain ⟨A, g, hA, e⟩ := h'
  obtain ⟨B, hB, hAB, o⟩ := exists_isConnectedOver_superset hG hF h hA.isRkFinite
  exact ⟨B, hB, o, IsConnectedOver.mono hG hF hA ⟨g, e⟩ hB hAB⟩

lemma connectedSubgroup_eq_bot (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {x : G} (h : leastSupport Γ M x ⊆ A) :
    connectedSubgroup Γ A x = ⊥ := by
  refine le_bot_iff.1 (connectedSubgroup_le_of_forall_mul_inv_mem ?_)
  rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
  rw [smul_eq_self_of_leastSupport_subset hG hF hσ h, smul_eq_self_of_leastSupport_subset hG hF hτ h, mul_inv_cancel]
  exact one_mem _

lemma genericDim_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (h : IsConnectedSubgroup Γ M H) : genericDim Γ M H ≤ n := by
  obtain ⟨A, g, hA, rfl⟩ := h
  exact (genericsOfConnectedSubgroup κ Γ M hG G n hF A g hA).1

lemma genericDim_mono (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (h : IsConnectedSubgroup Γ M H) {H' : Subgroup G}
    (h' : IsConnectedSubgroup Γ M H') (hle : H' ≤ H) :
    genericDim Γ M H' ≤ genericDim Γ M H ∧ (genericDim Γ M H ≤ genericDim Γ M H' → H' = H) := by
  obtain ⟨B, hB, o, o'⟩ := exists_isConnectedOver_of_two hG hF h h'
  obtain ⟨x, hx⟩ := o'.exists_isGenericOver hG hF hB
  have h1 : genericDim Γ M H' ≤ genericDim Γ M H := hx.2 ▸ o.relRank_le_genericDim hG hF hB (hle hx.1)
  refine ⟨h1, fun h2 => ?_⟩
  rw [← o'.connectedSubgroup_eq hG hF hB hx, o.connectedSubgroup_eq hG hF hB ⟨hle hx.1, hx.2.trans (le_antisymm h1 h2)⟩]

lemma exists_minimal_isConnectedSubgroup (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, IsConnectedSubgroup Γ M H) (ne : S.Nonempty) : ∃ H ∈ S, ∀ K ∈ S, K ≤ H → K = H := by
  obtain ⟨H, hH, hm⟩ := (InvImage.wf (genericDim Γ M (G := G)) wellFounded_lt).has_min S ne
  exact ⟨H, hH, fun K hK hle =>
    (genericDim_mono hG hF (hS H hH) (hS K hK) hle).2 (not_lt.1 (hm K hK))⟩

lemma exists_maximal_isConnectedSubgroup (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {S : Set (Subgroup G)}
    (hS : ∀ H ∈ S, IsConnectedSubgroup Γ M H) (ne : S.Nonempty) : ∃ H ∈ S, ∀ K ∈ S, H ≤ K → H = K := by
  obtain ⟨H, hH, hm⟩ :=
    (InvImage.wf (fun H : Subgroup G => n - (genericDim Γ M H).toNat) wellFounded_lt).has_min S ne
  refine ⟨H, hH, fun K hK hle => (genericDim_mono hG hF (hS K hK) (hS H hH) hle).2 ?_⟩
  have h1 := genericDim_le hG hF (hS H hH)
  have h2 := genericDim_le hG hF (hS K hK)
  have h3 : ¬ (n - (genericDim Γ M K).toNat < n - (genericDim Γ M H).toNat) := hm K hK
  lift genericDim Γ M H to ℕ using (h1.trans_lt (ENat.natCast_lt_top n)).ne with a
  lift genericDim Γ M K to ℕ using (h2.trans_lt (ENat.natCast_lt_top n)).ne with b
  simp only [ENat.toNat_natCast, Nat.cast_le] at *
  omega

lemma isRkFinite_biUnion_leastSupport (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {S : Set G} (hS : S.Finite) :
    M.IsRkFinite (⋃ h ∈ S, leastSupport Γ M h) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using Matroid.IsRkFinite.empty M
  | insert _ _ ih => rw [biUnion_insert]; exact (isRkFinite_leastSupport hG hF _).union ih

end ConnectedSubgroup

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup

universe u v w

theorem connectedSubgroupDimMonotone : ConnectedSubgroupDimMonotone.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF H hH
  obtain ⟨B, hB, -, o⟩ := exists_isConnectedOver_superset hG hF hH (.empty M)
  obtain ⟨x, hx⟩ := o.exists_isGenericOver hG hF hB
  refine ⟨fun H' h' hle => genericDim_mono hG hF hH h' hle, fun h0 => ?_, fun hf => ?_⟩
  · rw [← o.connectedSubgroup_eq hG hF hB hx]
    refine connectedSubgroup_eq_bot hG hF ?_
    rw [← hB.closure_eq, ← natRelRank_eq_zero_iff hG hF hB.isRkFinite]
    have := hx.2
    rw [h0, ← cast_natRelRank hG hF hB.isRkFinite] at this
    exact_mod_cast this
  · have hDRkFinite := isRkFinite_biUnion_leastSupport hG hF hf
    obtain ⟨y, hy, i⟩ := exists_mem_typeOrbit_isIndepOver hG hF hB.isRkFinite hDRkFinite x
    have gy := o.isGenericOver_of_mem_typeOrbit hG hF hB hx hy
    have fy := isRkFinite_leastSupport hG hF y
    rw [← o.connectedSubgroup_eq hG hF hB gy]
    refine connectedSubgroup_eq_bot hG hF ?_
    rw [← hB.closure_eq]
    exact (i.mono hG.ground fy hB.isRkFinite hDRkFinite subset_rfl
      (subset_biUnion_of_mem (u := fun h => leastSupport Γ M h) gy.1)).subset_closure_of_self
      hG.ground fy hB.isRkFinite

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
