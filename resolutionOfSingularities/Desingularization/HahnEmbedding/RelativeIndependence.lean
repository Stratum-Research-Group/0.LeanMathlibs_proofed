import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry

open Set Pointwise

namespace Desingularization.AbsorbingWords

section
variable {κ : Type*} {M : Matroid κ} {A B C D S T A' B' C' : Set κ}

noncomputable def rkNat (M : Matroid κ) (S : Set κ) : ℕ := (M.eRk S).toNat

noncomputable def relRkNat (M : Matroid κ) (C A : Set κ) : ℕ := rkNat M (C ∪ A) - rkNat M A

@[simp] lemma isRkFinite_union_iff : M.IsRkFinite (A ∪ B) ↔ M.IsRkFinite A ∧ M.IsRkFinite B :=
  ⟨fun h => ⟨h.subset subset_union_left, h.subset subset_union_right⟩, fun h => h.1.union h.2⟩

lemma isRkFinite_of_subset_closure (hT : M.IsRkFinite T) (h : S ⊆ M.closure T) : M.IsRkFinite S :=
  hT.closure.subset h

lemma cast_rkNat (h : M.IsRkFinite S) : (rkNat M S : ℕ∞) = M.eRk S :=
  ENat.natCast_toNat h.eRk_lt_top.ne

lemma rkNat_mono (hT : M.IsRkFinite T) (h : S ⊆ T) : rkNat M S ≤ rkNat M T := by
  have := M.eRk_mono h
  rw [← cast_rkNat hT, ← cast_rkNat (hT.subset h)] at this
  exact_mod_cast this

@[simp] lemma rkNat_closure : rkNat M (M.closure S) = rkNat M S := by simp [rkNat]

lemma rkNat_le_of_subset_closure (hT : M.IsRkFinite T) (h : S ⊆ M.closure T) : rkNat M S ≤ rkNat M T := by
  simpa using rkNat_mono hT.closure h

lemma rkNat_inter_add_rkNat_union_le (hS : M.IsRkFinite S) (hT : M.IsRkFinite T) :
    rkNat M (S ∩ T) + rkNat M (S ∪ T) ≤ rkNat M S + rkNat M T := by
  have := M.eRk_submod S T
  rw [← cast_rkNat hT, ← cast_rkNat hS, ← cast_rkNat (hS.union hT), ← cast_rkNat hS.inter_right] at this
  exact_mod_cast this

lemma relRkNat_add_rkNat (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    relRkNat M C A + rkNat M A = rkNat M (C ∪ A) :=
  Nat.sub_add_cancel (rkNat_mono (hC.union hA) subset_union_right)

lemma cast_relRkNat (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    (relRkNat M C A : ℕ∞) = M.eRk (C ∪ A) - M.eRk A := by
  rw [← cast_rkNat hA, ← cast_rkNat (hC.union hA), relRkNat, ENat.natCast_sub]

lemma relRkNat_le_relRkNat_of_subset_closure (hC' : M.IsRkFinite C') (hB : M.IsRkFinite B) (hA : A ⊆ M.closure B)
    (hC : C ⊆ M.closure (C' ∪ B)) : relRkNat M C B ≤ relRkNat M C' A := by
  have hAf := isRkFinite_of_subset_closure hB hA
  have hCf := isRkFinite_of_subset_closure (hC'.union hB) hC
  have h1 : rkNat M (C ∪ B) ≤ rkNat M (C' ∪ B) := by
    have : rkNat M (C ∪ B) ≤ rkNat M (M.closure (C' ∪ B) ∪ B) :=
      rkNat_mono (by simp [*]) (union_subset_union_left _ hC)
    simpa [rkNat, union_assoc] using this
  have h2 := rkNat_inter_add_rkNat_union_le (hC'.union hAf) hB.closure
  have h3 : rkNat M A ≤ rkNat M ((C' ∪ A) ∩ M.closure B) :=
    rkNat_mono hB.closure.inter_left (subset_inter subset_union_right hA)
  have h4 : rkNat M (C' ∪ B) ≤ rkNat M (C' ∪ A ∪ M.closure B) := by
    have : rkNat M (C' ∪ M.closure B) ≤ rkNat M (C' ∪ A ∪ M.closure B) :=
      rkNat_mono (by simp [*]) (union_subset_union_left _ subset_union_left)
    simpa [rkNat] using this
  have h5 := relRkNat_add_rkNat hCf hB
  have h6 := relRkNat_add_rkNat hC' hAf
  rw [rkNat_closure] at h2
  omega

lemma subset_closure_of_subset (hE : M.E = univ) (h : S ⊆ T) : S ⊆ M.closure T :=
  h.trans (M.subset_closure T (by simp [hE]))

lemma subset_closure_mono (h : S ⊆ M.closure T) (h' : T ⊆ D) : S ⊆ M.closure D :=
  h.trans (M.closure_subset_closure h')

lemma subset_closure_trans (h : S ⊆ M.closure T) (h' : T ⊆ M.closure D) : S ⊆ M.closure D :=
  h.trans (M.closure_subset_closure_of_subset_closure h')

lemma relRkNat_anti_right (hE : M.E = univ) (hC : M.IsRkFinite C) (hB : M.IsRkFinite B) (h : A ⊆ B) :
    relRkNat M C B ≤ relRkNat M C A :=
  relRkNat_le_relRkNat_of_subset_closure hC hB (subset_closure_of_subset hE h) (subset_closure_of_subset hE subset_union_left)

lemma relRkNat_le_rkNat (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) : relRkNat M C A ≤ rkNat M C := by
  have := rkNat_inter_add_rkNat_union_le hC hA
  have := relRkNat_add_rkNat hC hA
  omega

lemma relRkNat_closure_right : relRkNat M C (M.closure A) = relRkNat M C A := by simp [relRkNat, rkNat]

lemma relRkNat_union_eq_add (hC : M.IsRkFinite C) (hD : M.IsRkFinite D) (hA : M.IsRkFinite A) :
    relRkNat M (C ∪ D) A = relRkNat M C (A ∪ D) + relRkNat M D A := by
  have h1 := relRkNat_add_rkNat (hC.union hD) hA
  have h2 := relRkNat_add_rkNat hC (hA.union hD)
  have h3 := relRkNat_add_rkNat hD hA
  have e1 : C ∪ D ∪ A = C ∪ (A ∪ D) := by ac_rfl
  rw [e1] at h1
  rw [union_comm D A] at h3
  omega

lemma relRkNat_eq_zero_iff (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) :
    relRkNat M C A = 0 ↔ C ⊆ M.closure A := by
  constructor
  · intro h
    have h1 := relRkNat_add_rkNat hC hA
    have h2 : M.eRk (C ∪ A) ≤ M.eRk A := by
      rw [← cast_rkNat hA, ← cast_rkNat (hC.union hA)]
      exact_mod_cast (by omega)
    rw [hA.closure_eq_closure_of_subset_of_eRk_ge_eRk subset_union_right h2]
    exact subset_closure_of_subset hE subset_union_left
  · intro h
    have h1 := relRkNat_add_rkNat hC hA
    have := rkNat_le_of_subset_closure hA (union_subset h (subset_closure_of_subset hE subset_rfl))
    omega

lemma indepOver_iff_relRkNat_union_eq (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B) :
    IndepOver M C A B ↔ relRkNat M C (A ∪ B) = relRkNat M C A := by
  have h1 := relRkNat_add_rkNat hC hA
  have h2 := relRkNat_add_rkNat hC (hA.union hB)
  rw [IndepOver, ← cast_rkNat hA, ← cast_rkNat (hC.union hA), ← cast_rkNat (hA.union hB),
    ← cast_rkNat ((hC.union hA).union hB), union_assoc]
  norm_cast
  omega

lemma indepOver_iff_relRkNat_le (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) : IndepOver M C A B ↔ relRkNat M C A ≤ relRkNat M C (A ∪ B) := by
  have := relRkNat_anti_right hE hC (hA.union hB) (subset_union_left (s := A))
  rw [indepOver_iff_relRkNat_union_eq hC hA hB]
  omega

lemma IndepOver.symm (h : IndepOver M C A B) : IndepOver M B A C := by
  unfold IndepOver at *
  have e1 : B ∪ A ∪ C = C ∪ A ∪ B := by ac_rfl
  rw [e1, h, union_comm B A, union_comm A C, add_comm]

lemma IndepOver.mono_right (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IndepOver M C A B) (hB' : B' ⊆ M.closure (A ∪ B)) : IndepOver M C A B' := by
  have hf := isRkFinite_of_subset_closure (hA.union hB) hB'
  rw [indepOver_iff_relRkNat_le hE hC hA hf]
  rw [indepOver_iff_relRkNat_union_eq hC hA hB] at h
  rw [← h]
  exact relRkNat_le_relRkNat_of_subset_closure hC (hA.union hB) (union_subset (subset_closure_of_subset hE subset_union_left) hB')
    (subset_closure_of_subset hE subset_union_left)

lemma IndepOver.mono_left (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IndepOver M C A B) (hC' : C' ⊆ M.closure (A ∪ C)) : IndepOver M C' A B :=
  (h.symm.mono_right hE hB hA hC hC').symm

lemma IndepOver.mono (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IndepOver M C A B) (hC' : C' ⊆ C) (hB' : B' ⊆ B) : IndepOver M C' A B' :=
  (h.mono_left hE hC hA hB (subset_closure_of_subset hE (hC'.trans subset_union_right))).mono_right hE
    (hC.subset hC') hA hB (subset_closure_of_subset hE (hB'.trans subset_union_right))

lemma IndepOver.mono_base (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) (h : IndepOver M C A B) (h1 : A ⊆ M.closure A')
    (h2 : A' ⊆ M.closure (A ∪ B)) : IndepOver M C A' B := by
  have hf := isRkFinite_of_subset_closure (hA.union hB) h2
  rw [indepOver_iff_relRkNat_le hE hC hf hB]
  rw [indepOver_iff_relRkNat_union_eq hC hA hB] at h
  calc relRkNat M C A' ≤ relRkNat M C A := relRkNat_le_relRkNat_of_subset_closure hC hf h1 (subset_closure_of_subset hE subset_union_left)
    _ = relRkNat M C (A ∪ B) := h.symm
    _ ≤ relRkNat M C (A' ∪ B) := relRkNat_le_relRkNat_of_subset_closure hC (hA.union hB)
      (union_subset h2 (subset_closure_of_subset hE subset_union_right)) (subset_closure_of_subset hE subset_union_left)

lemma IndepOver.trans (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B)
    (hD : M.IsRkFinite D) (h1 : IndepOver M C A B) (h2 : IndepOver M C (A ∪ B) D) : IndepOver M C A (B ∪ D) := by
  rw [indepOver_iff_relRkNat_union_eq hC hA (hB.union hD), ← union_assoc, (indepOver_iff_relRkNat_union_eq hC (hA.union hB) hD).1 h2,
    (indepOver_iff_relRkNat_union_eq hC hA hB).1 h1]

lemma indepOver_closure_base : IndepOver M C (M.closure A) B ↔ IndepOver M C A B := by
  have e : ∀ X : Set κ, C ∪ X ∪ B = (C ∪ B) ∪ X := fun X => by ac_rfl
  simp [IndepOver, e]

lemma indepOver_union_base_right : IndepOver M C A (A ∪ B) ↔ IndepOver M C A B := by
  have e : C ∪ A ∪ (A ∪ B) = C ∪ A ∪ B := by ext; simp only [mem_union]; tauto
  simp only [IndepOver, e, ← union_assoc, union_self]

lemma IndepOver.subset_closure_of_self (hE : M.E = univ) (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (h : IndepOver M C A C) : C ⊆ M.closure A := by
  rw [indepOver_iff_relRkNat_union_eq hC hA hC, (relRkNat_eq_zero_iff hE hC (hA.union hC)).2
    (subset_closure_of_subset hE subset_union_right)] at h
  exact (relRkNat_eq_zero_iff hE hC hA).1 h.symm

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

lemma IsHomogeneousMatroidAction.rkNat_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (S : Set κ) : rkNat M (σ • S) = rkNat M S := by
  simp [rkNat, hG.eRk_smul]

lemma IsHomogeneousMatroidAction.relRkNat_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (C A : Set κ) :
    relRkNat M (σ • C) (σ • A) = relRkNat M C A := by
  simp [relRkNat, ← smul_set_union, hG.rkNat_smul]

lemma IsHomogeneousMatroidAction.relRkNat_smul_of_mem_fixingSubgroup (hG : IsHomogeneousMatroidAction Γ M) (h : σ ∈ fixingSubgroup Γ A) (C : Set κ) :
    relRkNat M (σ • C) A = relRkNat M C A := by
  rw [← hG.relRkNat_smul σ C A, smul_eq_self_of_mem_fixingSubgroup h]

lemma IsHomogeneousMatroidAction.isFiniteRankFlat_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (h : IsFiniteRankFlat M A) : IsFiniteRankFlat M (σ • A) :=
  ⟨Matroid.isFlat_iff_closure_eq.2 (by rw [hG.closure_smul, h.closure_eq]), hG.isRkFinite_smul σ h.2⟩

variable {Y : Type*} [MulAction Γ Y] {x y z : Y}

lemma supports_iff_forall_mem_fixingSubgroup : MulAction.Supports Γ A y ↔ ∀ σ ∈ fixingSubgroup Γ A, σ • y = y := by
  simp only [MulAction.Supports, mem_fixingSubgroup_iff]

lemma supports_smul (σ : Γ) (h : MulAction.Supports Γ A y) :
    MulAction.Supports Γ (σ • A) (σ • y) := by
  intro g hg
  have : (σ⁻¹ * g * σ) • y = y := h _ fun a ha => by
    rw [mul_smul, mul_smul, hg (smul_mem_smul_set ha), inv_smul_smul]
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
  exact this

lemma mem_fixingOrbit_self (A : Set κ) (y : Y) : y ∈ fixingOrbit Γ A y := ⟨1, one_mem _, one_smul _ _⟩

lemma smul_mem_fixingOrbit (h : σ ∈ fixingSubgroup Γ A) (hx : x ∈ fixingOrbit Γ A y) : σ • x ∈ fixingOrbit Γ A y := by
  obtain ⟨τ, hτ, rfl⟩ := hx
  exact ⟨σ * τ, mul_mem h hτ, mul_smul _ _ _⟩

lemma mem_fixingOrbit_symm (h : x ∈ fixingOrbit Γ A y) : y ∈ fixingOrbit Γ A x := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact ⟨τ⁻¹, inv_mem hτ, inv_smul_smul _ _⟩

lemma mem_fixingOrbit_trans (h : x ∈ fixingOrbit Γ A y) (h' : y ∈ fixingOrbit Γ A z) : x ∈ fixingOrbit Γ A z := by
  obtain ⟨τ, hτ, rfl⟩ := h
  exact smul_mem_fixingOrbit hτ h'

lemma fixingOrbit_eq_of_mem (h : x ∈ fixingOrbit Γ A y) : fixingOrbit Γ A x = fixingOrbit Γ A y :=
  subset_antisymm (fun _ hz => mem_fixingOrbit_trans hz h) (fun _ hz => mem_fixingOrbit_trans hz (mem_fixingOrbit_symm h))

lemma fixingOrbit_anti (h : A ⊆ B) (y : Y) : fixingOrbit Γ B y ⊆ fixingOrbit Γ A y :=
  fun _ ⟨σ, hσ, e⟩ => ⟨σ, mem_fixingSubgroup_of_subset hσ h, e⟩

end

end Desingularization.AbsorbingWords
