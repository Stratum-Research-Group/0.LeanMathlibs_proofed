import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CommutatorShapes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AbsorbingWordExistence
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace WordGroup
section
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y : Y} {B : Set κ} {r m : ℕ} {ℓ : Fin r → I × Bool} {J J' : Type}

lemma evalWord_eq_runWord (R : S.AdditiveFamily i₀ j₀) (u : List (I × Bool)) (a : Fin u.length → Fin N → κ) (y : Y) :
    S.evalWord u a y = runWord R (conjugatingWord u.get a) y := by
  induction u generalizing y with
  | nil => rfl
  | cons l u ih =>
    rw [MoveSystem.evalWord_cons, ih, conjugatingWord_succ (r := u.length)]
    rfl

lemma evalShape_eq_runWord (sh : List (ShapeLetter I (Fin m))) (α : Fin m → Fin N → κ) (s : κ) (y : Y) :
    S.evalShape R sh α s y = runWord R (sh.map (specializeLetter α s)) y := by
  induction sh generalizing y with
  | nil => rfl
  | cons t sh ih =>
    rcases t with ⟨l, j⟩ | b
    · exact ih _
    · exact ih _

lemma isLegalShape_of_isLegalWord {sh : List (ShapeLetter I (Fin m))} {α : Fin m → Fin N → κ} {s : κ}
    (h : IsLegalWord R (sh.map (specializeLetter α s)) y) : S.IsLegalShape R sh α s y := by
  rintro p q l j rfl
  rw [List.map_append, isLegalWord_append] at h
  rw [evalShape_eq_runWord]
  exact h.2.1

lemma isGenericBlock_sum_iff_inr_and_inl_union_blockRange [Fintype J] [Fintype J']
    (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B) {α : J ⊕ J' → Fin N → κ} :
    IsGenericBlock k B α ↔ IsGenericBlock k B (fun j => α (.inr j)) ∧
      IsGenericBlock k (B ∪ blockRange fun j => α (.inr j)) fun j => α (.inl j) := by
  rw [isGenericBlock_sum_iff hB]
  exact ⟨fun h => IsGenericOver.swap hB h.1 h.2, fun h => IsGenericOver.swap hB h.1 h.2⟩

lemma runWord_conjugate_specializeLetter_move_comm [Finite J] {sh : List (ShapeLetter I J)} (hP : ShapeIsCommutator R sh m) {l : I × Bool} {c : Fin N → κ}
    (hc : S.IsLegal y c) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {a a' : Fin r → Fin N → κ} {β : J → Fin N → κ} (a0 : IsGenericBlock k B a) (a1 : IsGenericBlock k B a')
    (a2 : IsGenericBlock k (B ∪ blockRange a') β)
    (h : ∀ y', S.xi y' = S.xi y → runWord R (conjugatingWord ℓ a') y' = runWord R (conjugatingWord ℓ a) (S.mv l c y'))
    (s : κ) (y' : Y) (hy : S.xi y' = S.xi y) :
    runWord R (wordInv (conjugatingWord ℓ a)) (runWord R (sh.map (specializeLetter β s)) (runWord R (conjugatingWord ℓ a) (S.mv l c y'))) =
      S.mv l c (runWord R (wordInv (conjugatingWord ℓ a')) (runWord R (sh.map (specializeLetter β s)) (runWord R (conjugatingWord ℓ a') y'))) := by
  have hL' : (S.L (S.xi y') : Set κ) ⊆ (AlgebraicIndependent.matroid k κ).closure B := by
    rw [hy]; exact subset_closure_of_subset rfl hL
  have u1 : IsLegalWord R (conjugatingWord ℓ a') y' := (isLegalWord_conjugatingWord_and_residueField_subset (IsGenericOver.of_subset_closure a1 hB hL')).1
  have a3 : IsGenericBlock k (S.L (S.xi (runWord R (conjugatingWord ℓ a') y'))) β :=
    isGenericBlock_iff_isGenericOver.2 ((isGenericOver_intermediateField_iff _ _).2 (algebraicIndependent_residueField_runWord hB hL' a1 (isGenericBlock_iff_isGenericOver.1 a2)))
  obtain ⟨ν, l', -, -, -, -, p⟩ := hP _ β a3
  have hz := (p s).grade_apply_of_grade_eq rfl
  rw [((p s).1 _ rfl).2] at hz
  obtain ⟨-, v2, v3⟩ := u1.wordInv_of_grade_eq hz
  rw [← h y' hy]
  generalize runWord R (wordInv (conjugatingWord ℓ a')) _ = y'' at v2 v3 ⊢
  have hc' := hc.of_grade_eq (v2.trans hy)
  rw [← v2] at hL'
  have u2 : IsLegalWord R (conjugatingWord ℓ a) (S.mv l c y'') := (isLegalWord_conjugatingWord_and_residueField_subset (IsGenericOver.of_subset_closure a0 hB
    (subset_closure_trans (S.residueField_move_subset_closure l hc') (union_subset hL' (subset_closure_of_subset rfl hcB))))).1
  rw [← v3, h y'' (v2.trans hy), u2.wordInv.2]

lemma runWord_conjugateShape_move_comm [Fintype J] {sh : List (ShapeLetter I J)} (hP : ShapeIsCommutator R sh m) {l : I × Bool} {c : Fin N → κ}
    (hc : S.IsLegal y c) (hB : (AlgebraicIndependent.matroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {α α' : Fin r ⊕ J → Fin N → κ} (hα : IsGenericBlock k B α) (hα' : IsGenericBlock k B α')
    (e : (fun j => α (.inr j)) = fun j => α' (.inr j))
    (h : ∀ y', S.xi y' = S.xi y → runWord R (conjugatingWord ℓ fun j => α' (.inl j)) y' =
      runWord R (conjugatingWord ℓ fun j => α (.inl j)) (S.mv l c y')) (s : κ) (y' : Y) (hy : S.xi y' = S.xi y) :
    runWord R ((conjugateShape ℓ sh).map (specializeLetter α s)) (S.mv l c y') =
      S.mv l c (runWord R ((conjugateShape ℓ sh).map (specializeLetter α' s)) y') := by
  obtain ⟨a1, a2⟩ := (isGenericBlock_sum_iff hB).1 hα'
  simp only [map_specializeLetter_conjugateShape, runWord_append]
  rw [e]
  exact runWord_conjugate_specializeLetter_move_comm hP hc hB hL hcB ((isGenericBlock_sum_iff hB).1 hα).1 a1 a2 h s y' hy

lemma shapeIsCommutator_renameBlocks {sh : List (ShapeLetter I J)} (h : ShapeIsCommutator R sh m) (h' : ShapeNontrivial R sh) (e : J ≃ J') :
    ShapeIsCommutator R (sh.map (renameBlocks e)) m ∧ ShapeNontrivial R (sh.map (renameBlocks e)) := by
  refine ⟨fun y α hα => ?_, fun y α hα => ?_⟩ <;> simp only [map_specializeLetter_renameBlocks]
  exacts [h y _ (isGenericBlock_comp hα e.injective), h' y _ (isGenericBlock_comp hα e.injective)]

end
end WordGroup

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
