import Desingularization.HahnEmbedding.FiberGroupAction

open Set

namespace Desingularization.AbsorbingWords.GenericFamilyEvaluation
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid (algebraicMatroid)

variable {k κ J : Type*} [Field k] [Field κ] [Algebra k κ] {A B : Set κ}

theorem eRk_eq_of_subset_closure {X Y : Set κ} (h1 : X ⊆ (algebraicMatroid k κ).closure Y) (h2 : Y ⊆ (algebraicMatroid k κ).closure X) :
    (algebraicMatroid k κ).eRk X = (algebraicMatroid k κ).eRk Y := by
  rw [← Matroid.eRk_closure_eq _ X, ← Matroid.eRk_closure_eq _ Y,
    subset_antisymm (Matroid.closure_subset_closure_of_subset_closure h1)
      (Matroid.closure_subset_closure_of_subset_closure h2)]

theorem range_union_subset_closure_of_mem_adjoin {a a' : J → κ} (h : ∀ j, a' j ∈ IntermediateField.adjoin k (B ∪ range a)) :
    range a' ∪ B ⊆ (algebraicMatroid k κ).closure (range a ∪ B) := by
  rintro x (⟨j, rfl⟩ | hx)
  · exact subset_closure_mono (adjoin_subset_algebraicMatroid_closure (k := k) (B ∪ range a)) (union_comm B (range a)).subset (h j)
  · exact subset_closure_of_subset algebraicMatroid_ground_eq_univ subset_union_right hx

theorem isGenericOver_of_mem_adjoin [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {a a' : J → κ} (h : IsGenericOver k B a)
    (h1 : ∀ j, a' j ∈ IntermediateField.adjoin k (B ∪ range a))
    (h2 : ∀ j, a j ∈ IntermediateField.adjoin k (B ∪ range a')) : IsGenericOver k B a' := by
  rw [isGenericOver_iff_relRkNat_eq_card hB] at h ⊢
  unfold relRkNat rkNat at h ⊢
  rwa [eRk_eq_of_subset_closure (range_union_subset_closure_of_mem_adjoin h1) (range_union_subset_closure_of_mem_adjoin h2)]

theorem mem_adjoin_union_range {b : κ} (hb : b ∈ IntermediateField.adjoin k B) (a : J → κ) :
    b ∈ IntermediateField.adjoin k (B ∪ range a) :=
  IntermediateField.adjoin.mono k B _ subset_union_left hb

theorem apply_mem_adjoin_union_range (a : J → κ) (j : J) : a j ∈ IntermediateField.adjoin k (B ∪ range a) :=
  IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)

theorem isGenericOver_add [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGenericOver k B d)
    (hb : ∀ j, b j ∈ IntermediateField.adjoin k B) : IsGenericOver k B (b + d) :=
  isGenericOver_of_mem_adjoin hB h (fun j => add_mem (mem_adjoin_union_range (hb j) d) (apply_mem_adjoin_union_range d j))
    (fun j => by
      have hd : d j = (b + d) j - b j := by simp
      rw [hd]
      exact sub_mem (apply_mem_adjoin_union_range _ j) (mem_adjoin_union_range (hb j) _))

theorem isGenericOver_sub [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGenericOver k B d)
    (hb : ∀ j, b j ∈ IntermediateField.adjoin k B) : IsGenericOver k B (b - d) :=
  isGenericOver_of_mem_adjoin hB h (fun j => sub_mem (mem_adjoin_union_range (hb j) d) (apply_mem_adjoin_union_range d j))
    (fun j => by
      have hd : d j = b j - (b - d) j := by simp
      rw [hd]
      exact sub_mem (mem_adjoin_union_range (hb j) _) (apply_mem_adjoin_union_range _ j))

theorem isGenericOver_add_of_subset [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGenericOver k B d)
    (hb : range b ⊆ B) (hA : A ⊆ B) : IsGenericOver k A (b + d) :=
  (isGenericOver_add hB h fun j => IntermediateField.subset_adjoin k B (hb ⟨j, rfl⟩)).mono hB hA

theorem isGenericOver_sub_of_subset [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGenericOver k B d)
    (hb : range b ⊆ B) (hA : A ⊆ B) : IsGenericOver k A (b - d) :=
  (isGenericOver_sub hB h fun j => IntermediateField.subset_adjoin k B (hb ⟨j, rfl⟩)).mono hB hA

end Desingularization.AbsorbingWords.GenericFamilyEvaluation
