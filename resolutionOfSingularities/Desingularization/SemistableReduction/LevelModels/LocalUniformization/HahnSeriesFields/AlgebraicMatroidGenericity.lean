import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdditiveParametrization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EquivariantExtensionExistence

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem algebraicMatroid_closure_eq_of_subset (L : IntermediateField k κ) {X : Set κ} (h : (L : Set κ) ⊆ X) :
    (algebraicMatroid L κ).closure X = (algebraicMatroid k κ).closure X := by
  rw [closure_intermediateField_eq_closure_union, union_eq_right.2 h]

theorem algebraicMatroid_eRk_eq_add_of_subset (L : IntermediateField k κ) {X : Set κ} (h : (L : Set κ) ⊆ X) :
    (algebraicMatroid k κ).eRk X = (algebraicMatroid k κ).eRk L + (algebraicMatroid L κ).eRk X := by
  rw [← eRk_union_intermediateField L X, union_eq_right.2 h]

theorem algebraicMatroid_eRk_ne_top {L : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L) :
    (algebraicMatroid k κ).eRk L ≠ ⊤ := Matroid.eRk_ne_top_iff.2 hL

theorem isAlgebraicallyGenericOver_iff_eRk {L : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L) {B : Set κ}
    (hB : (L : Set κ) ⊆ B) {N : ℕ} {α : Fin N → κ} :
    IsAlgebraicallyGenericOver L B α ↔ (algebraicMatroid k κ).eRk (B ∪ range α) = (algebraicMatroid k κ).eRk B + N := by
  rw [IsAlgebraicallyGenericOver, algebraicMatroid_eRk_eq_add_of_subset L (hB.trans subset_union_left), algebraicMatroid_eRk_eq_add_of_subset L hB, add_assoc]
  exact (WithTop.add_left_inj (algebraicMatroid_eRk_ne_top hL)).symm

theorem isAlgebraicallyGenericOver_congr_field {L L₀ : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (algebraicMatroid k κ).IsRkFinite L₀) {B : Set κ} (hSubfieldSubset : (L : Set κ) ⊆ B) (hB : (L₀ : Set κ) ⊆ B)
    {N : ℕ} {α : Fin N → κ} : IsAlgebraicallyGenericOver L₀ B α ↔ IsAlgebraicallyGenericOver L B α := by
  rw [isAlgebraicallyGenericOver_iff_eRk hL hSubfieldSubset, isAlgebraicallyGenericOver_iff_eRk hL₀ hB]

theorem subset_closure_empty (L : IntermediateField k κ) : (L : Set κ) ⊆ (algebraicMatroid L κ).closure ∅ := by
  rw [closure_intermediateField_eq_closure_union, union_empty]
  exact Matroid.subset_closure _ _ (subset_univ _)

theorem subset_of_isFlat {L : IntermediateField k κ} {B : Set κ} (h : (algebraicMatroid L κ).IsFlat B) :
    (L : Set κ) ⊆ B :=
  (subset_closure_empty L).trans (h.closure ▸ (algebraicMatroid L κ).closure_subset_closure (empty_subset B))

theorem algebraicMatroid_isFlat_of_le {L L₀ : IntermediateField k κ} (hle : L ≤ L₀) {B : Set κ}
    (h : (algebraicMatroid L₀ κ).IsFlat B) : (algebraicMatroid L κ).IsFlat B := by
  have h1 := subset_of_isFlat h
  rw [Matroid.isFlat_iff_closure_eq] at h ⊢
  rw [algebraicMatroid_closure_eq_of_subset L ((show (L : Set κ) ⊆ L₀ from hle).trans h1), ← algebraicMatroid_closure_eq_of_subset L₀ h1, h]

theorem isFiniteRankFlat_restrict_of_le {L L₀ : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {B : Set κ} (h : IsFiniteRankFlat (algebraicMatroid L₀ κ) B) :
    IsFiniteRankFlat (algebraicMatroid L κ) B ∧ (L₀ : Set κ) ⊆ B :=
  ⟨⟨algebraicMatroid_isFlat_of_le hle h.1, (isRkFinite_intermediateField_iff hL).2 ((isRkFinite_intermediateField_iff hL₀).1 h.2)⟩, subset_of_isFlat h.1⟩

theorem isAlgebraic_iff_mem_closure_empty {L : IntermediateField k κ} {x : κ} :
    IsAlgebraic L x ↔ x ∈ (algebraicMatroid L κ).closure ∅ := by
  rw [mem_closure_iff_isAlgebraic_adjoin, Algebra.adjoin_empty, Subalgebra.isAlgebraic_bot_iff (algebraMap L κ).injective]

theorem isAlgebraic_of_le {L L₀ : IntermediateField k κ} (hle : L ≤ L₀) {x : κ}
    (h : IsAlgebraic L x) : IsAlgebraic L₀ x := by
  rw [isAlgebraic_iff_mem_closure_empty, closure_intermediateField_eq_closure_union, union_empty] at h ⊢
  exact (algebraicMatroid k κ).closure_subset_closure hle h

end

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] (σ : κ ≃ₐ[k] κ)
  {L L' : IntermediateField k κ} (hσ : (L' : Set κ) = σ '' L)
include hσ

theorem algebraicMatroid_closure_image (X : Set κ) : (algebraicMatroid L' κ).closure (σ '' X) = σ '' (algebraicMatroid L κ).closure X := by
  rw [closure_intermediateField_eq_closure_union, closure_intermediateField_eq_closure_union, hσ, ← image_union, closure_image_algEquiv]

theorem algebraicMatroid_eRk_image (hL : (algebraicMatroid k κ).IsRkFinite L) (X : Set κ) :
    (algebraicMatroid L' κ).eRk (σ '' X) = (algebraicMatroid L κ).eRk X := by
  have h1 := eRk_union_intermediateField L' (σ '' X)
  have h2 := eRk_union_intermediateField L X
  have h3 : ∀ s, (algebraicMatroid k κ).eRk (σ '' s) = (algebraicMatroid k κ).eRk s := fun s =>
    eRk_image_of_injective σ.toAlgHom σ.injective s
  rw [hσ, ← image_union, h3, h3, h2] at h1
  exact ((WithTop.add_left_inj (algebraicMatroid_eRk_ne_top hL)).1 h1).symm

theorem algebraicMatroid_isRkFinite_image_iff (hL : (algebraicMatroid k κ).IsRkFinite L) {X : Set κ} :
    (algebraicMatroid L' κ).IsRkFinite (σ '' X) ↔ (algebraicMatroid L κ).IsRkFinite X := by
  rw [← Matroid.eRk_ne_top_iff, ← Matroid.eRk_ne_top_iff, algebraicMatroid_eRk_image σ hσ hL]

theorem algebraicMatroid_isFlat_image_iff {X : Set κ} : (algebraicMatroid L' κ).IsFlat (σ '' X) ↔ (algebraicMatroid L κ).IsFlat X := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, algebraicMatroid_closure_image σ hσ,
    (image_injective.2 σ.injective).eq_iff]

theorem isFiniteRankFlat_image_iff (hL : (algebraicMatroid k κ).IsRkFinite L) {X : Set κ} :
    IsFiniteRankFlat (algebraicMatroid L' κ) (σ '' X) ↔ IsFiniteRankFlat (algebraicMatroid L κ) X := by
  rw [IsFiniteRankFlat, IsFiniteRankFlat, algebraicMatroid_isFlat_image_iff σ hσ, algebraicMatroid_isRkFinite_image_iff σ hσ hL]

theorem isAlgebraicallyGenericOver_image_iff (hL : (algebraicMatroid k κ).IsRkFinite L) {B : Set κ} {N : ℕ} {α : Fin N → κ} :
    IsAlgebraicallyGenericOver L' (σ '' B) (fun i => σ (α i)) ↔ IsAlgebraicallyGenericOver L B α := by
  rw [IsAlgebraicallyGenericOver, IsAlgebraicallyGenericOver, ← algebraicMatroid_eRk_image σ hσ hL B, ← algebraicMatroid_eRk_image σ hσ hL, image_union, ← range_comp]
  rfl

theorem isAlgebraic_map {x : κ} (h : IsAlgebraic L x) : IsAlgebraic L' (σ x) := by
  rw [isAlgebraic_iff_mem_closure_empty] at h ⊢
  rw [← image_empty σ, algebraicMatroid_closure_image σ hσ]
  exact mem_image_of_mem _ h

end

section
variable {κ : Type*}

theorem eRk_range_le_of_fin (M : Matroid κ) {N : ℕ} (α : Fin N → κ) : M.eRk (range α) ≤ N := by
  refine (M.eRk_le_encard _).trans ?_
  rw [← image_univ]
  exact (encard_image_le _ _).trans (by simp)

theorem exists_subset_eRk_add_and_subset_closure (M : Matroid κ) (hE : M.E = univ) {B : Set κ} (fB : M.IsRkFinite B)
    {N : ℕ} {α : Fin N → κ} (hα : M.eRk (B ∪ range α) = M.eRk B + N) (A : Finset κ) :
    ∃ β : Set κ, β ⊆ A ∧ M.eRk (B ∪ β ∪ range α) = M.eRk (B ∪ β) + N ∧
      (A : Set κ) ⊆ M.closure (B ∪ β ∪ range α) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simpa using hα, by simp⟩
  | insert x A hx ih =>
    obtain ⟨β, h1, h2, h3⟩ := ih
    by_cases hc : x ∈ M.closure (B ∪ β ∪ range α)
    · refine ⟨β, h1.trans (by simp), h2, ?_⟩
      rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hc, h3⟩
    · have fβ : M.IsRkFinite (B ∪ β) :=
        fB.union (M.isRkFinite_of_finite ((A.finite_toSet).subset h1))
      have e1 : B ∪ insert x β ∪ range α = insert x (B ∪ β ∪ range α) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have e2 : B ∪ insert x β = insert x (B ∪ β) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have e3 : insert x (B ∪ β) ∪ range α = insert x (B ∪ β ∪ range α) := by
        ext; simp only [mem_union, mem_insert_iff]; tauto
      have k1 : M.eRk (insert x (B ∪ β ∪ range α)) = M.eRk (B ∪ β) + N + 1 := by
        rw [M.eRk_insert_eq_add_one ⟨by simp [hE], hc⟩, h2]
      have u1 : M.eRk (insert x (B ∪ β ∪ range α)) ≤ M.eRk (insert x (B ∪ β)) + N := by
        rw [← e3]
        exact (M.eRk_union_le_eRk_add_eRk _ _).trans (add_le_add le_rfl (eRk_range_le_of_fin M α))
      have u2 : M.eRk (insert x (B ∪ β)) ≤ M.eRk (B ∪ β) + 1 := M.eRk_insert_le_add_one _ _
      have ft : M.eRk (B ∪ β) ≠ ⊤ := Matroid.eRk_ne_top_iff.2 fβ
      refine ⟨insert x β, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset_insert h1
      · rw [e1, e2]
        have u3 : M.eRk (insert x (B ∪ β)) = M.eRk (B ∪ β) + 1 := by
          refine le_antisymm u2 ?_
          have : M.eRk (B ∪ β) + 1 + N ≤ M.eRk (insert x (B ∪ β)) + N := by
            rw [add_right_comm, ← k1]; exact u1
          exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top N)).1 this
        rw [k1, u3, add_right_comm]
      · rw [Finset.coe_insert, insert_subset_iff, e1]
        refine ⟨M.mem_closure_of_mem (mem_insert _ _) (by simp [hE]), h3.trans ?_⟩
        exact M.closure_subset_closure (subset_insert _ _)

end

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

theorem isAlgebraicallyGenericOver_empty_iff (L : Type*) [Field L] [Algebra L κ] {N : ℕ} {α : Fin N → κ} :
    IsAlgebraicallyGenericOver L ∅ α ↔ AlgebraicIndependent L α := by
  rw [IsAlgebraicallyGenericOver, empty_union, Matroid.eRk_empty, zero_add, algebraicIndependent_iff_natRank_range_eq_card,
    ← cast_natRank ((algebraicMatroid L κ).isRkFinite_of_finite (finite_range α)), Fintype.card_fin]
  exact Nat.cast_inj

theorem isAlgebraicallyGenericOver_intermediateField_iff {L L₀ : IntermediateField k κ} (hL : (algebraicMatroid k κ).IsRkFinite L)
    (hL₀ : (algebraicMatroid k κ).IsRkFinite L₀) (hle : L ≤ L₀) {N : ℕ} {α : Fin N → κ} :
    IsAlgebraicallyGenericOver L (L₀ : Set κ) α ↔ AlgebraicIndependent L₀ α := by
  rw [isAlgebraicallyGenericOver_iff_eRk hL hle, eRk_union_intermediateField L₀, ← isAlgebraicallyGenericOver_empty_iff, IsAlgebraicallyGenericOver, empty_union,
    Matroid.eRk_empty, zero_add]
  exact WithTop.add_left_inj (algebraicMatroid_eRk_ne_top hL₀)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FiberGroup
