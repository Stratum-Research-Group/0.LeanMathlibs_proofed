import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

section
variable {κ : Type*} {M : Matroid κ} {A B C D S T A' B' C' : Set κ}

noncomputable def natRank (M : Matroid κ) (S : Set κ) : ℕ := (M.eRk S).toNat

noncomputable def relativeRank (M : Matroid κ) (C A : Set κ) : ℕ := natRank M (C ∪ A) - natRank M A

@[simp] lemma isRkFinite_union_iff : M.IsRkFinite (A ∪ B) ↔ M.IsRkFinite A ∧ M.IsRkFinite B :=
  ⟨fun h => ⟨h.subset subset_union_left, h.subset subset_union_right⟩, fun h => h.1.union h.2⟩

lemma isRkFinite_of_subset_closure (hT : M.IsRkFinite T) (h : S ⊆ M.closure T) : M.IsRkFinite S :=
  hT.closure.subset h

lemma cast_natRank (h : M.IsRkFinite S) : (natRank M S : ℕ∞) = M.eRk S :=
  ENat.natCast_toNat h.eRk_lt_top.ne

lemma natRank_mono (hT : M.IsRkFinite T) (h : S ⊆ T) : natRank M S ≤ natRank M T := by
  have := M.eRk_mono h
  rw [← cast_natRank hT, ← cast_natRank (hT.subset h)] at this
  exact_mod_cast this

@[simp] lemma natRank_closure : natRank M (M.closure S) = natRank M S := by simp [natRank]

lemma natRank_le_of_subset_closure (hT : M.IsRkFinite T) (h : S ⊆ M.closure T) : natRank M S ≤ natRank M T := by
  simpa using natRank_mono hT.closure h

lemma natRank_inter_add_natRank_union_le (hS : M.IsRkFinite S) (hT : M.IsRkFinite T) :
    natRank M (S ∩ T) + natRank M (S ∪ T) ≤ natRank M S + natRank M T := by
  have := M.eRk_submod S T
  rw [← cast_natRank hT, ← cast_natRank hS, ← cast_natRank (hS.union hT), ← cast_natRank hS.inter_right] at this
  exact_mod_cast this

lemma relativeRank_add_natRank (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    relativeRank M C A + natRank M A = natRank M (C ∪ A) :=
  Nat.sub_add_cancel (natRank_mono (hC.union hA) subset_union_right)

lemma cast_relativeRank (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    (relativeRank M C A : ℕ∞) = M.eRk (C ∪ A) - M.eRk A := by
  rw [← cast_natRank hA, ← cast_natRank (hC.union hA), relativeRank, ENat.natCast_sub]

lemma relativeRank_le_of_subset_closure (hC' : M.IsRkFinite C') (hB : M.IsRkFinite B) (hA : A ⊆ M.closure B)
    (hC : C ⊆ M.closure (C' ∪ B)) : relativeRank M C B ≤ relativeRank M C' A := by
  have hAf := isRkFinite_of_subset_closure hB hA
  have hCf := isRkFinite_of_subset_closure (hC'.union hB) hC
  have h1 : natRank M (C ∪ B) ≤ natRank M (C' ∪ B) := by
    have : natRank M (C ∪ B) ≤ natRank M (M.closure (C' ∪ B) ∪ B) :=
      natRank_mono (by simp [*]) (union_subset_union_left _ hC)
    simpa [natRank, union_assoc] using this
  have h2 := natRank_inter_add_natRank_union_le (hC'.union hAf) hB.closure
  have h3 : natRank M A ≤ natRank M ((C' ∪ A) ∩ M.closure B) :=
    natRank_mono hB.closure.inter_left (subset_inter subset_union_right hA)
  have h4 : natRank M (C' ∪ B) ≤ natRank M (C' ∪ A ∪ M.closure B) := by
    have : natRank M (C' ∪ M.closure B) ≤ natRank M (C' ∪ A ∪ M.closure B) :=
      natRank_mono (by simp [*]) (union_subset_union_left _ subset_union_left)
    simpa [natRank] using this
  have h5 := relativeRank_add_natRank hCf hB
  have h6 := relativeRank_add_natRank hC' hAf
  rw [natRank_closure] at h2
  omega

lemma subset_closure_of_subset (hE : M.E = univ) (h : S ⊆ T) : S ⊆ M.closure T :=
  h.trans (M.subset_closure T (by simp [hE]))

lemma subset_closure_mono_right (h : S ⊆ M.closure T) (h' : T ⊆ D) : S ⊆ M.closure D :=
  h.trans (M.closure_subset_closure h')

lemma subset_closure_trans (h : S ⊆ M.closure T) (h' : T ⊆ M.closure D) : S ⊆ M.closure D :=
  h.trans (M.closure_subset_closure_of_subset_closure h')

lemma relativeRank_anti_right (hE : M.E = univ) (hC : M.IsRkFinite C) (hB : M.IsRkFinite B) (h : A ⊆ B) :
    relativeRank M C B ≤ relativeRank M C A :=
  relativeRank_le_of_subset_closure hC hB (subset_closure_of_subset hE h) (subset_closure_of_subset hE subset_union_left)

lemma relativeRank_le_natRank (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) : relativeRank M C A ≤ natRank M C := by
  have := natRank_inter_add_natRank_union_le hC hA
  have := relativeRank_add_natRank hC hA
  omega

lemma relativeRank_closure_right : relativeRank M C (M.closure A) = relativeRank M C A := by simp [relativeRank, natRank]

lemma relativeRank_union_eq_add (hC : M.IsRkFinite C) (hD : M.IsRkFinite D) (hA : M.IsRkFinite A) :
    relativeRank M (C ∪ D) A = relativeRank M C (A ∪ D) + relativeRank M D A := by
  have h1 := relativeRank_add_natRank (hC.union hD) hA
  have h2 := relativeRank_add_natRank hC (hA.union hD)
  have h3 := relativeRank_add_natRank hD hA
  have e1 : C ∪ D ∪ A = C ∪ (A ∪ D) := by ac_rfl
  rw [e1] at h1
  rw [union_comm D A] at h3
  omega

lemma relativeRank_eq_zero_iff (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    relativeRank M C A = 0 ↔ C ⊆ M.closure A := by
  constructor
  · intro h
    have h1 := relativeRank_add_natRank hC hA
    have h2 : M.eRk (C ∪ A) ≤ M.eRk A := by
      rw [← cast_natRank hA, ← cast_natRank (hC.union hA)]
      exact_mod_cast (by omega)
    rw [hA.closure_eq_closure_of_subset_of_eRk_ge_eRk subset_union_right h2]
    exact subset_closure_of_subset hE subset_union_left
  · intro h
    have h1 := relativeRank_add_natRank hC hA
    have := natRank_le_of_subset_closure hA (union_subset h (subset_closure_of_subset hE subset_rfl))
    omega

lemma isIndepOver_iff_relativeRank_union_eq (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B) :
    IsIndepOver M C A B ↔ relativeRank M C (A ∪ B) = relativeRank M C A := by
  have h1 := relativeRank_add_natRank hC hA
  have h2 := relativeRank_add_natRank hC (hA.union hB)
  rw [IsIndepOver, ← cast_natRank hA, ← cast_natRank (hC.union hA), ← cast_natRank (hA.union hB),
    ← cast_natRank ((hC.union hA).union hB), union_assoc]
  norm_cast
  omega

lemma isIndepOver_iff_relativeRank_le (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) : IsIndepOver M C A B ↔ relativeRank M C A ≤ relativeRank M C (A ∪ B) := by
  have := relativeRank_anti_right hE hC (hA.union hB) (subset_union_left (s := A))
  rw [isIndepOver_iff_relativeRank_union_eq hC hA hB]
  omega

lemma IsIndepOver.symm (h : IsIndepOver M C A B) : IsIndepOver M B A C := by
  unfold IsIndepOver at *
  have e1 : B ∪ A ∪ C = C ∪ A ∪ B := by ac_rfl
  rw [e1, h, union_comm B A, union_comm A C, add_comm]

lemma IsIndepOver.mono_right (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IsIndepOver M C A B) (hB' : B' ⊆ M.closure (A ∪ B)) : IsIndepOver M C A B' := by
  have hf := isRkFinite_of_subset_closure (hA.union hB) hB'
  rw [isIndepOver_iff_relativeRank_le hE hC hA hf]
  rw [isIndepOver_iff_relativeRank_union_eq hC hA hB] at h
  rw [← h]
  exact relativeRank_le_of_subset_closure hC (hA.union hB) (union_subset (subset_closure_of_subset hE subset_union_left) hB')
    (subset_closure_of_subset hE subset_union_left)

lemma IsIndepOver.mono_left (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IsIndepOver M C A B) (hC' : C' ⊆ M.closure (A ∪ C)) : IsIndepOver M C' A B :=
  (h.symm.mono_right hE hB hA hC hC').symm

lemma IsIndepOver.mono (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IsIndepOver M C A B) (hC' : C' ⊆ C) (hB' : B' ⊆ B) : IsIndepOver M C' A B' :=
  (h.mono_left hE hC hA hB (subset_closure_of_subset hE (hC'.trans subset_union_right))).mono_right hE
    (hC.subset hC') hA hB (subset_closure_of_subset hE (hB'.trans subset_union_right))

lemma IsIndepOver.mono_base (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IsIndepOver M C A B) (h1 : A ⊆ M.closure A')
    (h2 : A' ⊆ M.closure (A ∪ B)) : IsIndepOver M C A' B := by
  have hf := isRkFinite_of_subset_closure (hA.union hB) h2
  rw [isIndepOver_iff_relativeRank_le hE hC hf hB]
  rw [isIndepOver_iff_relativeRank_union_eq hC hA hB] at h
  calc relativeRank M C A' ≤ relativeRank M C A := relativeRank_le_of_subset_closure hC hf h1 (subset_closure_of_subset hE subset_union_left)
    _ = relativeRank M C (A ∪ B) := h.symm
    _ ≤ relativeRank M C (A' ∪ B) := relativeRank_le_of_subset_closure hC (hA.union hB)
      (union_subset h2 (subset_closure_of_subset hE subset_union_right)) (subset_closure_of_subset hE subset_union_left)

lemma IsIndepOver.trans (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B)
    (hD : M.IsRkFinite D) (h1 : IsIndepOver M C A B) (h2 : IsIndepOver M C (A ∪ B) D) : IsIndepOver M C A (B ∪ D) := by
  rw [isIndepOver_iff_relativeRank_union_eq hC hA (hB.union hD), ← union_assoc, (isIndepOver_iff_relativeRank_union_eq hC (hA.union hB) hD).1 h2,
    (isIndepOver_iff_relativeRank_union_eq hC hA hB).1 h1]

lemma isIndepOver_closure_base_iff : IsIndepOver M C (M.closure A) B ↔ IsIndepOver M C A B := by
  have e : ∀ X : Set κ, C ∪ X ∪ B = (C ∪ B) ∪ X := fun X => by ac_rfl
  simp [IsIndepOver, e]

lemma isIndepOver_union_base_right_iff : IsIndepOver M C A (A ∪ B) ↔ IsIndepOver M C A B := by
  have e : C ∪ A ∪ (A ∪ B) = C ∪ A ∪ B := by ext; simp only [mem_union]; tauto
  simp only [IsIndepOver, e, ← union_assoc, union_self]

lemma IsIndepOver.subset_closure_of_self (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (h : IsIndepOver M C A C) : C ⊆ M.closure A := by
  rw [isIndepOver_iff_relativeRank_union_eq hC hA hC, (relativeRank_eq_zero_iff hE hC (hA.union hC)).2
    (subset_closure_of_subset hE subset_union_right)] at h
  exact (relativeRank_eq_zero_iff hE hC hA).1 h.symm

lemma IsFiniteRankFlat.isRkFinite (h : IsFiniteRankFlat M A) : M.IsRkFinite A := h.2

lemma IsFiniteRankFlat.closure_eq (h : IsFiniteRankFlat M A) : M.closure A = A := h.1.closure

lemma isFiniteRankFlat_closure (h : M.IsRkFinite A) : IsFiniteRankFlat M (M.closure A) := ⟨M.isFlat_closure A, h.closure⟩

lemma IsFiniteRankFlat.inter (hE : M.E = univ) (hA : IsFiniteRankFlat M A) (hB : IsFiniteRankFlat M B) : IsFiniteRankFlat M (A ∩ B) := by
  refine ⟨Matroid.isFlat_iff_closure_eq.2 (subset_antisymm (subset_inter ?_ ?_)
    (subset_closure_of_subset hE subset_rfl)), hA.2.inter_right⟩
  · exact (M.closure_subset_closure inter_subset_left).trans hA.closure_eq.subset
  · exact (M.closure_subset_closure inter_subset_right).trans hB.closure_eq.subset

end

section
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {A B C D S : Set κ} {σ τ : Γ}

lemma mem_fixingSubgroup_iff : σ ∈ fixingSubgroup Γ A ↔ ∀ a ∈ A, σ • a = a := _root_.mem_fixingSubgroup_iff Γ

lemma mem_fixingSubgroup_of_subset (h : σ ∈ fixingSubgroup Γ B) (hAB : A ⊆ B) : σ ∈ fixingSubgroup Γ A :=
  mem_fixingSubgroup_iff.2 fun a ha => mem_fixingSubgroup_iff.1 h a (hAB ha)

lemma smul_eq_self_of_mem_fixingSubgroup (h : σ ∈ fixingSubgroup Γ A) : σ • A = A := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [mem_fixingSubgroup_iff.1 h b hb] using hb
  · exact fun ha => ⟨a, ha, mem_fixingSubgroup_iff.1 h a ha⟩

lemma IsHomogeneousMatroidAction.isRkFinite_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (h : M.IsRkFinite S) : M.IsRkFinite (σ • S) := by
  rw [← Matroid.eRk_lt_top_iff, hG.eRk_smul]
  exact h.eRk_lt_top

lemma IsHomogeneousMatroidAction.natRank_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (S : Set κ) : natRank M (σ • S) = natRank M S := by
  simp [natRank, hG.eRk_smul]

lemma IsHomogeneousMatroidAction.relativeRank_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (C A : Set κ) :
    relativeRank M (σ • C) (σ • A) = relativeRank M C A := by
  simp [relativeRank, ← smul_set_union, hG.natRank_smul]

lemma IsHomogeneousMatroidAction.relativeRank_smul_of_mem_fixingSubgroup (hG : IsHomogeneousMatroidAction Γ M) (h : σ ∈ fixingSubgroup Γ A) (C : Set κ) :
    relativeRank M (σ • C) A = relativeRank M C A := by
  rw [← hG.relativeRank_smul σ C A, smul_eq_self_of_mem_fixingSubgroup h]

lemma IsHomogeneousMatroidAction.isFiniteRankFlat_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (h : IsFiniteRankFlat M A) : IsFiniteRankFlat M (σ • A) :=
  ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [hG.closure_smul, h.closure_eq]), hG.isRkFinite_smul σ h.2⟩

variable {Y : Type*} [MulAction Γ Y] {x y z : Y}

lemma supports_iff_forall_fixingSubgroup : MulAction.Supports Γ A y ↔ ∀ σ ∈ fixingSubgroup Γ A, σ • y = y := by
  simp only [MulAction.Supports, mem_fixingSubgroup_iff]

lemma supports_smul (σ : Γ) (h : MulAction.Supports Γ A y) :
    MulAction.Supports Γ (σ • A) (σ • y) := by
  intro g hg
  have : (σ⁻¹ * g * σ) • y = y := h _ fun a ha => by
    rw [mul_smul, mul_smul, hg (smul_mem_smul_set ha), inv_smul_smul]
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this

lemma mem_typeOrbit_self (A : Set κ) (y : Y) : y ∈ typeOrbit Γ A y := ⟨1, one_mem _, one_smul _ _⟩

lemma smul_mem_typeOrbit (h : σ ∈ fixingSubgroup Γ A) (hx : x ∈ typeOrbit Γ A y) : σ • x ∈ typeOrbit Γ A y := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  exact ⟨σ * τ, mul_mem h hτ, mul_smul _ _ _⟩

lemma mem_typeOrbit_symm (h : x ∈ typeOrbit Γ A y) : y ∈ typeOrbit Γ A x := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact ⟨τ⁻¹, inv_mem hτ, inv_smul_smul _ _⟩

lemma mem_typeOrbit_trans (h : x ∈ typeOrbit Γ A y) (h' : y ∈ typeOrbit Γ A z) : x ∈ typeOrbit Γ A z := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact smul_mem_typeOrbit hτ h'

lemma typeOrbit_eq_of_mem (h : x ∈ typeOrbit Γ A y) : typeOrbit Γ A x = typeOrbit Γ A y :=
  subset_antisymm (fun _ hz => mem_typeOrbit_trans hz h) (fun _ hz => mem_typeOrbit_trans hz (mem_typeOrbit_symm h))

lemma typeOrbit_anti (h : A ⊆ B) (y : Y) : typeOrbit Γ B y ⊆ typeOrbit Γ A y :=
  fun _ ⟨σ, hσ, e⟩ => ⟨σ, mem_fixingSubgroup_of_subset hσ h, e⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
