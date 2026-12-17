import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid (algebraicMatroid)

variable {k κ J : Type*} [Field k] [Field κ] [Algebra k κ] {A B : Set κ}

theorem algebraicMatroid_eRk_eq_of_subset_closure {X Y : Set κ} (h1 : X ⊆ (algebraicMatroid k κ).closure Y) (h2 : Y ⊆ (algebraicMatroid k κ).closure X) :
    (algebraicMatroid k κ).eRk X = (algebraicMatroid k κ).eRk Y := by
  rw [← Matroid.eRk_closure_eq _ X, ← Matroid.eRk_closure_eq _ Y,
    subset_antisymm (Matroid.closure_subset_closure_of_subset_closure h1)
      (Matroid.closure_subset_closure_of_subset_closure h2)]

theorem range_union_subset_closure {a a' : J → κ} (h : ∀ j, a' j ∈ IntermediateField.adjoin k (B ∪ range a)) :
    range a' ∪ B ⊆ (algebraicMatroid k κ).closure (range a ∪ B) := by
  rintro x (⟨j, rfl⟩ | hx)
  · exact subset_closure_mono_right (adjoin_subset_closure (k := k) (B ∪ range a)) (union_comm B (range a)).subset (h j)
  · exact subset_closure_of_subset algebraicMatroid_ground_eq_univ subset_union_right hx

theorem isGeneric_of_mem_adjoin [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {a a' : J → κ} (h : IsGeneric k B a)
    (h1 : ∀ j, a' j ∈ IntermediateField.adjoin k (B ∪ range a))
    (h2 : ∀ j, a j ∈ IntermediateField.adjoin k (B ∪ range a')) : IsGeneric k B a' := by
  rw [isGeneric_iff_relativeRank_eq_card hB] at h ⊢
  unfold relativeRank natRank at h ⊢
  rwa [algebraicMatroid_eRk_eq_of_subset_closure (range_union_subset_closure h1) (range_union_subset_closure h2)]

theorem mem_adjoin_union_range_of_mem_adjoin {b : κ} (hb : b ∈ IntermediateField.adjoin k B) (a : J → κ) :
    b ∈ IntermediateField.adjoin k (B ∪ range a) :=
  IntermediateField.adjoin.mono k B _ subset_union_left hb

theorem apply_mem_adjoin_union_range (a : J → κ) (j : J) : a j ∈ IntermediateField.adjoin k (B ∪ range a) :=
  IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)

theorem isGeneric_add [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGeneric k B d)
    (hb : ∀ j, b j ∈ IntermediateField.adjoin k B) : IsGeneric k B (b + d) :=
  isGeneric_of_mem_adjoin hB h (fun j => add_mem (mem_adjoin_union_range_of_mem_adjoin (hb j) d) (apply_mem_adjoin_union_range d j))
    (fun j => by
      have : d j = (b + d) j - b j := by simp
      rw [this]
      exact sub_mem (apply_mem_adjoin_union_range _ j) (mem_adjoin_union_range_of_mem_adjoin (hb j) _))

theorem isGeneric_sub [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGeneric k B d)
    (hb : ∀ j, b j ∈ IntermediateField.adjoin k B) : IsGeneric k B (b - d) :=
  isGeneric_of_mem_adjoin hB h (fun j => sub_mem (mem_adjoin_union_range_of_mem_adjoin (hb j) d) (apply_mem_adjoin_union_range d j))
    (fun j => by
      have : d j = b j - (b - d) j := by simp
      rw [this]
      exact sub_mem (mem_adjoin_union_range_of_mem_adjoin (hb j) _) (apply_mem_adjoin_union_range _ j))

theorem isGeneric_add_of_range_subset [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGeneric k B d)
    (hb : range b ⊆ B) (hA : A ⊆ B) : IsGeneric k A (b + d) :=
  (isGeneric_add hB h fun j => IntermediateField.subset_adjoin k B (hb ⟨j, rfl⟩)).of_subset hB hA

theorem isGeneric_sub_of_subset [Fintype J] (hB : (algebraicMatroid k κ).IsRkFinite B) {b d : J → κ} (h : IsGeneric k B d)
    (hb : range b ⊆ B) (hA : A ⊆ B) : IsGeneric k A (b - d) :=
  (isGeneric_sub hB h fun j => IntermediateField.subset_adjoin k B (hb ⟨j, rfl⟩)).of_subset hB hA

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GenericTuple
