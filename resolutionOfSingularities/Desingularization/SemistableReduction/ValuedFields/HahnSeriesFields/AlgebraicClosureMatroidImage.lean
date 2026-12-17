import Mathlib
open Algebra Set

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid

noncomputable abbrev matrixRing (K A : Type*) [Field K] [CommRing A] [IsDomain A] [Algebra K A] :
    Matroid A := AlgebraicIndependent.matroid K A

section
variable {K P S : Type*} [Field K] [CommRing P] [CommRing S] [IsDomain P] [IsDomain S]
  [Algebra K P] [Algebra K S]

theorem mem_algebraicClosure_iff {s : Set P} {x : P} : x ∈ (matrixRing K P).closure s ↔ IsAlgebraic (adjoin K s) x := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]

theorem map_mem_algebraicClosure (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {s : Set P} {x : P}
    (hx : x ∈ (matrixRing K P).closure s) : φ x ∈ (matrixRing K S).closure (φ '' s) := by
  rw [mem_algebraicClosure_iff] at hx ⊢
  rw [← AlgHom.map_adjoin]
  exact hx.ringHom_of_comp_eq (φ.subalgebraMap (adjoin K s)).toRingHom φ.toRingHom
    (fun a b h => Subtype.ext (hφ (congrArg Subtype.val h))) (by ext; rfl)

theorem indep_image (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {s : Set P}
    (hs : (matrixRing K P).Indep s) : (matrixRing K S).Indep (φ '' s) := by
  have h : AlgebraicIndependent K (φ ∘ ((↑) : s → P)) :=
    AlgebraicIndependent.map' (AlgebraicIndependent.matroid_indep_iff.mp hs) hφ
  have := h.to_subtype_range' (t := φ '' s) (by ext; simp)
  exact this

theorem isBasis_image (φ : P →ₐ[K] S) (hφ : Function.Injective φ) {I s : Set P}
    (hs : (matrixRing K P).IsBasis I s) : (matrixRing K S).IsBasis (φ '' I) (φ '' s) := by
  refine (indep_image φ hφ hs.indep).isBasis_of_subset_of_subset_closure
    (image_mono hs.subset) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact map_mem_algebraicClosure φ hφ (hs.subset_closure hx)

theorem eRk_image (φ : P →ₐ[K] S) (hφ : Function.Injective φ) (s : Set P) :
    (matrixRing K S).eRk (φ '' s) = (matrixRing K P).eRk s := by
  obtain ⟨I, hI⟩ := (matrixRing K P).exists_isBasis s
  rw [← (isBasis_image φ hφ hI).encard_eq_eRk, ← hI.encard_eq_eRk, hφ.encard_image]

noncomputable def closureAlgebra (K : Type*) {P : Type*} [Field K] [CommRing P] [IsDomain P] [Algebra K P]
    (s : Set P) : Subalgebra K P :=
  (Subalgebra.algebraicClosure (adjoin K s) P).restrictScalars K

theorem coe_algebraicClosureSubalgebra (s : Set P) : (closureAlgebra K s : Set P) = (matrixRing K P).closure s := by
  rw [AlgebraicIndependent.matroid_closure_eq]; rfl

theorem closure_of_isBase {L : Type*} [Field L] [Algebra K L] [Algebra L P] [IsScalarTower K L P]
    (s : Set P) : (matrixRing L P).closure s = (matrixRing K P).closure (range (algebraMap L P) ∪ s) := by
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
  rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff, ← h]
  rfl
end

end Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid
