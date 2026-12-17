import Mathlib

open Algebra Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

noncomputable abbrev algebraicMatroid (K A : Type*) [Field K] [CommRing A] [IsDomain A] [Algebra K A] :
    Matroid A := AlgebraicIndependent.matroid K A

section
variable {K P S : Type*} [Field K] [CommRing P] [CommRing S] [IsDomain P] [IsDomain S]
  [Algebra K P] [Algebra K S]

theorem mem_closure_iff_isAlgebraic_adjoin {s : Set P} {x : P} : x ∈ (algebraicMatroid K P).closure s ↔ IsAlgebraic (adjoin K s) x := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

theorem map_mem_closure_image (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {s : Set P} {x : P}
    (hx : x ∈ (algebraicMatroid K P).closure s) : φ x ∈ (algebraicMatroid K S).closure (φ '' s) := by
  rw [mem_closure_iff_isAlgebraic_adjoin] at hx ⊢
  rw [← AlgHom.map_adjoin]
  exact hx.ringHom_of_comp_eq (φ.subalgebraMap (adjoin K s)).toRingHom φ.toRingHom
    (fun a b h => Subtype.ext (hφ (congrArg Subtype.val h))) (by ext; rfl)

theorem indep_image_of_injective (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {s : Set P}
    (hs : (algebraicMatroid K P).Indep s) : (algebraicMatroid K S).Indep (φ '' s) := by
  have h : AlgebraicIndependent K (φ ∘ ((↑) : s → P)) :=
    AlgebraicIndependent.map' (AlgebraicIndependent.matroid_indep_iff.mp hs) hφ
  have := h.to_subtype_range' (t := φ '' s) (by ext; simp)
  exact this

theorem isBasis_image_of_injective (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {I s : Set P}
    (hs : (algebraicMatroid K P).IsBasis I s) : (algebraicMatroid K S).IsBasis (φ '' I) (φ '' s) := by
  refine (indep_image_of_injective φ hφ hs.indep).isBasis_of_subset_of_subset_closure
    (image_mono hs.subset) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_closure_image φ hφ (hs.subset_closure hx)

theorem eRk_image_of_injective (φ : P →ₐ[K] S) (hφ : Function.Injective φ) (s : Set P) :
    (algebraicMatroid K S).eRk (φ '' s) = (algebraicMatroid K P).eRk s := by
  obtain ⟨I, hI⟩ := (algebraicMatroid K P).exists_isBasis s
  rw [← (isBasis_image_of_injective φ hφ hI).encard_eq_eRk, ← hI.encard_eq_eRk, hφ.encard_image]

theorem closure_image_algEquiv (σ : P ≃ₐ[K] P) (s : Set P) :
    (algebraicMatroid K P).closure (σ '' s) = σ '' (algebraicMatroid K P).closure s := by
  apply subset_antisymm
  · intro x hx
    have := map_mem_closure_image σ.symm.toAlgHom σ.symm.injective hx
    refine ⟨σ.symm x, ?_, by simp⟩
    simpa [← image_comp] using this
  · rintro _ ⟨x, hx, rfl⟩
    exact map_mem_closure_image σ.toAlgHom σ.injective hx

noncomputable def matroidClosureSubalgebra (K : Type*) {P : Type*} [Field K] [CommRing P] [IsDomain P] [Algebra K P]
    (s : Set P) : Subalgebra K P :=
  (Subalgebra.algebraicClosure (adjoin K s) P).restrictScalars K

theorem coe_matroidClosureSubalgebra (s : Set P) : (matroidClosureSubalgebra K s : Set P) = (algebraicMatroid K P).closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq]; rfl

theorem adjoin_subset_closure (s : Set P) : (adjoin K s : Set P) ⊆ (algebraicMatroid K P).closure s := by
  rw [← coe_matroidClosureSubalgebra]
  refine adjoin_le (S := matroidClosureSubalgebra K s) ?_
  rw [coe_matroidClosureSubalgebra]
  exact (algebraicMatroid K P).subset_closure s

theorem closure_eq_closure_union_range_algebraMap {L : Type*} [Field L] [Algebra K L] [Algebra L P] [IsScalarTower K L P]
    (s : Set P) : (algebraicMatroid L P).closure s = (algebraicMatroid K P).closure (range (algebraMap L P) ∪ s) := by
  have h : (adjoin L s).restrictScalars K = adjoin K (range (algebraMap L P) ∪ s) := by
    apply le_antisymm
    · intro x hx
      rw [Subalgebra.mem_restrictScalars] at hx
      induction hx using adjoin_induction with
      | mem x hx => exact subset_adjoin (Or.inr hx)
      | algebraMap r => exact subset_adjoin (Or.inl ⟨r, rfl⟩)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · refine adjoin_le ?_
      rintro x (⟨r, rfl⟩ | hx)
      · exact (adjoin L s).algebraMap_mem r
      · exact subset_adjoin (R := L) hx
  ext x
  rw [mem_closure_iff_isAlgebraic_adjoin, mem_closure_iff_isAlgebraic_adjoin, ← h]
  rfl
end

theorem eRk_union_eq_add_of_closure_eq_closure_union {α : Type*} (M N : Matroid α) (hM : M.E = univ) (hN : N.E = univ)
    (A : Set α) (h : ∀ s, N.closure s = M.closure (A ∪ s)) (s : Set α) :
    M.eRk (A ∪ s) = M.eRk A + N.eRk s := by
  obtain ⟨I, hI⟩ := M.exists_isBasis A (by simp [hM])
  obtain ⟨J, hJ, hSubsetBasis⟩ := hI.indep.subset_isBasis_of_subset (X := I ∪ s) subset_union_left
    (by simp [hM])
  have hcl : ∀ t, N.closure t = M.closure (I ∪ t) := fun t => by
    rw [h, ← M.closure_union_closure_left_eq A, ← hI.closure_eq_closure,
      M.closure_union_closure_left_eq]
  have hind : N.Indep (J \ I) := by
    rw [Matroid.indep_iff_forall_notMem_closure_sdiff (by simp [hN])]
    intro e he hc
    rw [hcl] at hc
    refine hJ.indep.notMem_closure_sdiff_of_mem he.1 (M.closure_subset_closure ?_ hc)
    rintro x (hx | hx)
    · exact ⟨hSubsetBasis hx, fun hxe => he.2 (hxe ▸ hx)⟩
    · exact ⟨hx.1.1, hx.2⟩
  have hB : N.IsBasis (J \ I) s := by
    refine hind.isBasis_of_subset_of_subset_closure (fun x hx => ?_) ?_
    · exact (hJ.subset hx.1).resolve_left hx.2
    · rw [hcl, union_sdiff_cancel hSubsetBasis]
      exact subset_union_right.trans hJ.subset_closure
  have h1 : M.eRk (A ∪ s) = M.eRk (I ∪ s) := by
    rw [← M.eRk_closure_eq, ← h, hcl, M.eRk_closure_eq]
  rw [h1, ← hJ.encard_eq_eRk, ← hI.encard_eq_eRk, ← hB.encard_eq_eRk, add_comm,
    encard_sdiff_add_encard_of_subset hSubsetBasis]

theorem indep_union_and_disjoint_of_eRk_union_eq_add {α : Type*} (N : Matroid α) {B C u w : Set α}
    (hu : N.IsBasis u B) (hw : N.IsBasis w C) (fu : u.Finite) (fw : w.Finite)
    (h : N.eRk (B ∪ C) = N.eRk B + N.eRk C) : N.Indep (u ∪ w) ∧ Disjoint u w := by
  have h1 : N.eRk (B ∪ C) = N.eRk (u ∪ w) := by
    rw [← N.eRk_closure_eq, ← N.closure_union_closure_left_eq, ← N.closure_union_closure_right_eq,
      ← hu.closure_eq_closure, ← hw.closure_eq_closure, N.closure_union_closure_left_eq,
      N.closure_union_closure_right_eq, N.eRk_closure_eq]
  rw [h1, ← hu.encard_eq_eRk, ← hw.encard_eq_eRk] at h
  have h2 : (u ∪ w).encard = u.encard + w.encard :=
    le_antisymm (encard_union_le _ _) (h ▸ N.eRk_le_encard _)
  refine ⟨(Matroid.indep_iff_eRk_eq_encard_of_finite (fu.union fw)).mpr (by rw [h, h2]), ?_⟩
  have h3 := encard_union_add_encard_inter u w
  rw [← h2] at h3
  have h4 : (u ∩ w).encard = 0 := by
    have hne := (fu.union fw).encard_lt_top.ne
    exact WithTop.add_left_cancel hne (h3.trans (add_zero _).symm)
  exact disjoint_iff_inter_eq_empty.mpr (encard_eq_zero.mp h4)

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
