import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CentralOneParameterWord
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AbsorbingWord
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BalancedWordSpecialization
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace FlipBalancedShape
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup

section
variable {I : Type*} {J J' : Type}

def flipLetter : ShapeLetter I J → ShapeLetter I J := Sum.map (fun t => ((t.1.1, !t.1.2), t.2)) id

def IsFlipBalanced (sh : List (ShapeLetter I J)) : Prop := (sh.map flipLetter).Perm sh

lemma IsFlipBalanced.append {a b : List (ShapeLetter I J)} (ha : IsFlipBalanced a) (hb : IsFlipBalanced b) : IsFlipBalanced (a ++ b) := by
  rw [IsFlipBalanced, List.map_append]
  exact List.Perm.append ha hb

lemma IsFlipBalanced.perm {a b : List (ShapeLetter I J)} (h : a.Perm b) (ha : IsFlipBalanced a) : IsFlipBalanced b :=
  ((h.map flipLetter).symm.trans ha).trans h

lemma isFlipBalanced_singleton_inr (b : Bool) : IsFlipBalanced ([.inr b] : List (ShapeLetter I J)) := List.Perm.refl _

lemma isFlipBalanced_invShapeLetter_pair (t : ShapeLetter I J) : IsFlipBalanced [invShapeLetter t, t] := by
  rcases t with ⟨⟨i, b⟩, j⟩ | b
  · simpa [IsFlipBalanced, flipLetter, invShapeLetter] using List.Perm.swap _ _ []
  · exact List.Perm.refl _

lemma isFlipBalanced_invShape_append (X : List (ShapeLetter I J)) : IsFlipBalanced (invShape X ++ X) := by
  induction X with
  | nil => exact List.Perm.refl _
  | cons t X ih =>
    have e : invShape (t :: X) = invShape X ++ [invShapeLetter t] := by simp [invShape]
    refine IsFlipBalanced.perm ?_ ((isFlipBalanced_invShapeLetter_pair t).append ih)
    rw [e]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact (List.perm_append_comm_assoc [invShapeLetter t, t] (invShape X) X)

lemma isFlipBalanced_append_append_invShape (X : List (ShapeLetter I J)) {Y : List (ShapeLetter I J)} (hY : IsFlipBalanced Y) :
    IsFlipBalanced (X ++ (Y ++ invShape X)) := by
  refine IsFlipBalanced.perm ?_ (hY.append (isFlipBalanced_invShape_append X))
  rw [← List.append_assoc Y]
  exact List.perm_append_comm

lemma isFlipBalanced_map_renameBlocks (f : J → J') {sh : List (ShapeLetter I J)} (h : IsFlipBalanced sh) : IsFlipBalanced (sh.map (renameBlocks f)) := by
  have e : (sh.map (renameBlocks f)).map flipLetter = (sh.map flipLetter).map (renameBlocks f) := by
    simp only [List.map_map]
    congr 1
    funext t
    rcases t with ⟨l, j⟩ | b <;> rfl
  rw [IsFlipBalanced, e]
  exact h.map _

lemma isFlipBalanced_conjugateShape {r : ℕ} (ℓ : Fin r → I × Bool) {sh : List (ShapeLetter I J)} (h : IsFlipBalanced sh) :
    IsFlipBalanced (conjugateShape ℓ sh) :=
  isFlipBalanced_append_append_invShape _ (isFlipBalanced_map_renameBlocks _ h)

lemma isFlipBalanced_commutatorShape {r : ℕ} (sh : List (ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) :
    IsFlipBalanced (commutatorShape sh ℓ i) := by
  refine IsFlipBalanced.perm ?_ ((isFlipBalanced_invShape_append ((conjugateShape ℓ [.inl ((i, true), ())]).map (renameBlocks .inr))).append
    (isFlipBalanced_invShape_append (sh.map (renameBlocks (Sum.inl : J → J ⊕ Fin r ⊕ Unit)))))
  simp only [commutatorShape, List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

end

section
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y}

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
  (hG : ∀ i, S.HasComposableMoves i)

include hinf hG

lemma exists_shape_loop_not_mem_upperCentralSeriesIn {m : ℕ}
    (hm : ¬ genericConjugateSubgroup R {i₀} (S.xi y₀) ≤ upperCentralSeriesIn (genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} (S.xi y₀)) m) (j q : ℕ)
    (e : j + q = m) : ∃ (J : Type) (_ : Fintype J) (sh : List (ShapeLetter I J)), IsFlipBalanced sh ∧ ShapeIsCommutator R sh j ∧
      ∃ α s γ, IsGenericBlock k (S.L (S.xi y₀)) α ∧ IsLegalLoop R (S.xi y₀) (sh.map (specializeLetter α s)) γ ∧
        γ ∉ upperCentralSeriesIn (genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} (S.xi y₀)) q := by
  have fL := S.L_fin (S.xi y₀)
  induction j generalizing q with
  | zero =>
    rw [genericConjugateSubgroup, Subgroup.closure_le, not_subset] at hm
    obtain ⟨γ, ⟨r, ℓ, i, rfl, a, b, h1, h2, h3⟩, hγ⟩ := hm
    refine ⟨Fin r, inferInstance, _, isFlipBalanced_append_append_invShape _ (isFlipBalanced_singleton_inr _), shapeIsCommutator_zero hinf ℓ, a, b j₀, γ, h1, ?_, by
      rwa [← e, zero_add] at hγ⟩
    obtain ⟨γ', h'⟩ := exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr (b j₀)) h1 trivial (R.rho_xi _ _)
    rw [h3.eq_of_runWord_eq_at_point h' (by
      rw [runWord_conjugateWord, runWord_conjugateWord]
      exact congrArg _ (R.rho_mv _ _ (algebraicIndependent_residueField_runWord fL (subset_closure_of_subset rfl subset_rfl) h1 h2)))]
    simp only [List.map_append, map_specializeLetter_invShape, map_specializeLetter_blockShape]
    exact h'
  | succ j ih =>
    obtain ⟨J, _, sh, -, hP, α, s, γ, h1, h2, h3⟩ := ih (q + 1) (by omega)
    obtain ⟨ν, l, -, p2, p3, -, p5⟩ := hP y₀ α h1
    have hγ : γ ∈ genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} (S.xi y₀) := by
      rw [h2.eq_of_runWord_eq_on_fiber (p5 s) fun _ _ => rfl]
      exact iteratedCommutator_mem (genericConjugateSubgroup_singleton_le (p3 s)) p2
    have f1 := fL.union (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.isRkFinite_blockRange α)
    have := mt (mem_upperCentralSeriesIn_succ (genericConjugateSubgroup_eq_closure_generators hinf (fun _ h => h) hG f1 subset_union_left) hγ) h3
    push Not at this
    obtain ⟨δ, ⟨r, ℓ, i, hi, a, b, g1, g2, g3⟩, hδ⟩ := this
    refine ⟨J ⊕ Fin r ⊕ Unit, inferInstance, commutatorShape sh ℓ i, isFlipBalanced_commutatorShape sh ℓ i, shapeIsCommutator_commutatorShape hP hi,
      Sum.elim α (Sum.elim a fun _ => b), s, _, ?_, isLegalLoop_commutatorShape h2 g3, hδ⟩
    exact (isGenericBlock_sum_iff fL).2 ⟨h1, (isGenericBlock_sum_iff f1).2 ⟨g1, isGenericBlock_unit_iff.2 g2⟩⟩

lemma exists_isFlipBalanced_shape_of_connectedSubgroupsNilpotent (hN : S.ConnectedSubgroupsNilpotent) : ∃ (m : ℕ) (J : Type) (_ : Fintype J) (sh : List (ShapeLetter I J)),
    IsFlipBalanced sh ∧ (∀ y, IteratedCommutatorCentralHom (genericConjugateSubgroup R {i₀} (S.xi y)) (genericConjugateSubgroup R {i | S.IsGradedTrivialFamily i} (S.xi y)) m) ∧
    ShapeIsCommutator R sh m ∧ ShapeNontrivial R sh := by
  obtain ⟨-, y₀, -⟩ := R.rho_ne
  obtain ⟨m, h1, h2⟩ := exists_iteratedCommutatorCentralHom_not_le_upperCentralSeriesIn (R := R) hinf hG hN y₀
  obtain ⟨J, _, sh, p0, p1, α, s, γ, p2, p3, p4⟩ := exists_shape_loop_not_mem_upperCentralSeriesIn hinf hG h2 m 0 rfl
  exact ⟨m, J, inferInstance, sh, p0, h1, p1, shapeNontrivial_of_isLegalLoop_ne_one p2 p3 fun e => p4 (e ▸ one_mem _)⟩

end
end FlipBalancedShape

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FlipBalancedShape
universe u v w x

theorem existsBalancedGroupWord_of_existsAbsorbingWord (hA : ExistsAbsorbingWord.{u, v, w, x}) : ExistsBalancedGroupWord.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf hG hN i₀ j₀ R
  obtain ⟨u, hu⟩ := hA k κ 𝒜 Y Ξ I N n S hinf hG
  obtain ⟨m, J, _, sh, hb, hg, hP, hT⟩ := exists_isFlipBalanced_shape_of_connectedSubgroupsNilpotent (R := R) hinf hG hN
  obtain ⟨hP', hT'⟩ := shapeIsCommutator_conjugateShape hinf hG hP hT u.get
  let e := Fintype.equivFin (Fin u.length ⊕ J)
  obtain ⟨hP'', hT''⟩ := shapeIsCommutator_renameBlocks hP' hT' e
  refine ⟨_, (conjugateShape u.get sh).map (renameBlocks e), isFlipBalanced_map_renameBlocks e (isFlipBalanced_conjugateShape u.get hb), fun y α hα => ?_,
    fun i y c B hc hB hL hcB => ?_⟩
  · generalize (conjugateShape u.get sh).map (renameBlocks e) = sh' at hP'' hT'' ⊢
    simp only [evalShape_eq_runWord]
    obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := hP'' y α hα
    obtain ⟨g1, g2⟩ := hg y l h1 h2
    have ev1 : ∀ s z, S.xi z = S.xi y → runWord R (sh'.map (specializeLetter α s)) z = iteratedCommutator (ν s) l z :=
      fun s z hz => ((h5 s).1 z hz).2.symm
    refine ⟨fun s => ⟨isLegalShape_of_isLegalWord ((h5 s).1 y rfl).1, by rw [ev1 s y rfl, (h5 s).grade_apply_of_grade_eq rfl]⟩,
      fun s t => ?_, ?_, fun β s t hβ => ?_, fun i b s hi hb => ?_⟩
    · rw [ev1 _ y rfl, ev1 t y rfl, ev1 s _ ((h5 t).grade_apply_of_grade_eq rfl), h4, g2 _ (h3 s) _ (h3 t)]
      rfl
    · obtain ⟨s, γ, p1, p2⟩ := hT'' y α hα
      exact ⟨s, fun q => p2 (p1.eq_of_runWord_eq_at_point (w' := []) ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ _ => rfl⟩ q)⟩
    · obtain ⟨ν', l', k1, k2, k3, -, k5⟩ := hP'' y β hβ
      rw [← ((k5 t).1 y rfl).2, ev1 s y rfl, ev1 s _ ((k5 t).grade_apply_of_grade_eq rfl),
        ← ((k5 t).1 _ ((h5 s).grade_apply_of_grade_eq rfl)).2]
      exact congrArg (· y) ((g1 _ (h3 s)).2 _ ((hg y l' k1 k2).1 _ (k3 t)).1).eq
    · have fL := S.L_fin (S.xi y)
      have b1 : IsGenericBlock k (S.L (S.xi y)) (Fin.elim0 : Fin 0 → Fin N → κ) :=
        algebraicIndependent_empty_type
      have b2 : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.IsGenericOver k (S.L (S.xi y) ∪ blockRange (Fin.elim0 : Fin 0 → Fin N → κ)) b := by
        rw [blockRange, range_eq_empty, union_empty, isGenericOver_intermediateField_iff]
        exact hb
      obtain ⟨δ, hδ⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := Fin.elim0) hi fL (subset_closure_of_subset rfl subset_rfl) b1 b2
      have e1 : ∀ z, S.xi z = S.xi y → S.mv (i, true) b z = δ z := fun z hz => (hδ.1 z hz).2.symm
      rw [e1 y rfl, ev1 s y rfl, ev1 s _ (hδ.grade_apply_of_grade_eq rfl), e1 _ ((h5 s).grade_apply_of_grade_eq rfl)]
      exact congrArg (· y) ((g1 _ (h3 s)).2 δ
        (Subgroup.subset_closure ⟨0, _, i, hi, _, b, b1, b2, hδ⟩)).eq
  · simp only [evalShape_eq_runWord, map_specializeLetter_renameBlocks]
    have key : ∀ (a : Fin u.length → Fin N → κ) (β : J → Fin N → κ), IsGenericBlock k B β →
        IsGenericBlock k (B ∪ blockRange β) a → IsGenericBlock k B (Sum.elim a β) := fun a β h1 h2 =>
      (isGenericBlock_sum_iff_inr_and_inl_union_blockRange hB).2 ⟨h1, h2⟩
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · have h0 := isGenericBlock_comp hα e.injective
      obtain ⟨h1, h2⟩ := (isGenericBlock_sum_iff_inr_and_inl_union_blockRange hB).1 h0
      obtain ⟨a, a1, a2⟩ := (hu i y c _ hc (hB.union (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.isRkFinite_blockRange _)) (hL.trans subset_union_left)
        (hcB.trans subset_union_left)).2 _ h2
      refine ⟨_, isGenericBlock_comp (key a _ h1 a1) e.symm.injective, fun s y' hy => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact runWord_conjugateShape_move_comm hP hc hB hL hcB h0 (key a _ h1 a1) rfl
        (fun z hz => by rw [← evalWord_eq_runWord, ← evalWord_eq_runWord]; exact a2 z hz) s y' hy
    · have h0 := isGenericBlock_comp hα e.injective
      obtain ⟨h1, h2⟩ := (isGenericBlock_sum_iff_inr_and_inl_union_blockRange hB).1 h0
      obtain ⟨a, a1, a2⟩ := (hu i y c _ hc (hB.union (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.isRkFinite_blockRange _)) (hL.trans subset_union_left)
        (hcB.trans subset_union_left)).1 _ h2
      refine ⟨_, isGenericBlock_comp (key a _ h1 a1) e.symm.injective, fun s y' hy => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact runWord_conjugateShape_move_comm hP hc hB hL hcB (key a _ h1 a1) h0 rfl
        (fun z hz => by rw [← evalWord_eq_runWord, ← evalWord_eq_runWord]; exact a2 z hz) s y' hy

theorem existsBalancedGroupWord : ExistsBalancedGroupWord.{u, v, w, x} := existsBalancedGroupWord_of_existsAbsorbingWord existsAbsorbingWord

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
