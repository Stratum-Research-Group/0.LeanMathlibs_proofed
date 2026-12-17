import Desingularization.HahnEmbedding.AdditiveCommutingWordShape
import Desingularization.HahnEmbedding.WordSupportRelativeRank
import Desingularization.SemistableReduction.EquivariantFamilies.RealizationByPointActions
open Set

namespace Desingularization.SemistableReduction.EquivariantActions
namespace BalancedWord
open Desingularization.AbsorbingWords.GenericWords

section
variable {I : Type*} {J J' : Type}

def flipLetter : Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J → Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J := Sum.map (fun t => ((t.1.1, !t.1.2), t.2)) id

def IsBalanced (sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)) : Prop := (sh.map flipLetter).Perm sh

lemma IsBalanced.append {a b : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)} (ha : IsBalanced a) (hb : IsBalanced b) : IsBalanced (a ++ b) := by
  rw [IsBalanced, List.map_append]
  exact List.Perm.append ha hb

lemma IsBalanced.perm {a b : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)} (h : a.Perm b) (ha : IsBalanced a) : IsBalanced b :=
  ((h.map flipLetter).symm.trans ha).trans h

lemma isBalanced_singleton_inr (b : Bool) : IsBalanced ([.inr b] : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)) := List.Perm.refl _

lemma isBalanced_pair_shapeLetterInv (t : Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J) : IsBalanced [Desingularization.AbsorbingWords.GenericWords.shapeLetterInv t, t] := by
  rcases t with ⟨⟨i, b⟩, j⟩ | b
  · simpa [IsBalanced, flipLetter, Desingularization.AbsorbingWords.GenericWords.shapeLetterInv] using List.Perm.swap _ _ []
  · exact List.Perm.refl _

lemma isBalanced_shapeInv_append_self (X : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)) : IsBalanced (Desingularization.AbsorbingWords.GenericWords.shapeInv X ++ X) := by
  induction X with
  | nil => exact List.Perm.refl _
  | cons t X ih =>
    have e : Desingularization.AbsorbingWords.GenericWords.shapeInv (t :: X) = Desingularization.AbsorbingWords.GenericWords.shapeInv X ++ [Desingularization.AbsorbingWords.GenericWords.shapeLetterInv t] := by simp [Desingularization.AbsorbingWords.GenericWords.shapeInv]
    refine IsBalanced.perm ?_ ((isBalanced_pair_shapeLetterInv t).append ih)
    rw [e]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact (List.perm_append_comm_assoc [Desingularization.AbsorbingWords.GenericWords.shapeLetterInv t, t] (Desingularization.AbsorbingWords.GenericWords.shapeInv X) X)

lemma isBalanced_append_append_shapeInv (X : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)) {Y : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)} (hY : IsBalanced Y) :
    IsBalanced (X ++ (Y ++ Desingularization.AbsorbingWords.GenericWords.shapeInv X)) := by
  refine IsBalanced.perm ?_ (hY.append (isBalanced_shapeInv_append_self X))
  rw [← List.append_assoc Y]
  exact List.perm_append_comm

lemma isBalanced_map_reindex (f : J → J') {sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)} (h : IsBalanced sh) : IsBalanced (sh.map (Desingularization.AbsorbingWords.GenericWords.reindex f)) := by
  have e : (sh.map (Desingularization.AbsorbingWords.GenericWords.reindex f)).map flipLetter = (sh.map flipLetter).map (Desingularization.AbsorbingWords.GenericWords.reindex f) := by
    simp only [List.map_map]
    congr 1
    funext t
    rcases t with ⟨l, j⟩ | b <;> rfl
  rw [IsBalanced, e]
  exact h.map _

lemma isBalanced_conjugateShape {r : ℕ} (ℓ : Fin r → I × Bool) {sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)} (h : IsBalanced sh) :
    IsBalanced (Desingularization.AbsorbingWords.GenericWords.conjugateShape ℓ sh) :=
  isBalanced_append_append_shapeInv _ (isBalanced_map_reindex _ h)

lemma isBalanced_commutatorShape {r : ℕ} (sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) :
    IsBalanced (Desingularization.AbsorbingWords.GenericWords.commutatorShape sh ℓ i) := by
  refine IsBalanced.perm ?_ ((isBalanced_shapeInv_append_self ((Desingularization.AbsorbingWords.GenericWords.conjugateShape ℓ [.inl ((i, true), ())]).map (Desingularization.AbsorbingWords.GenericWords.reindex .inr))).append
    (isBalanced_shapeInv_append_self (sh.map (Desingularization.AbsorbingWords.GenericWords.reindex (Sum.inl : J → J ⊕ Fin r ⊕ Unit)))))
  simp only [Desingularization.AbsorbingWords.GenericWords.commutatorShape, List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

end

section
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y}

variable [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite univ)
  (hG : ∀ i, S.MovesCompose i)

include hinf hG

lemma exists_isBalanced_isCommutatorShape_of_not_le {m : ℕ}
    (hm : ¬ Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i₀} (S.xi y₀) ≤ Desingularization.AbsorbingWords.GenericWords.upperCentralSeriesMap (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y₀)) m) (j q : ℕ)
    (e : j + q = m) : ∃ (J : Type) (_ : Fintype J) (sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)), IsBalanced sh ∧ Desingularization.AbsorbingWords.GenericWords.IsCommutatorShape R sh j ∧
      ∃ α s γ, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y₀)) α ∧ Desingularization.AbsorbingWords.GenericWords.IsLegalLoop R (S.xi y₀) (sh.map (Desingularization.AbsorbingWords.GenericWords.instantiate α s)) γ ∧
        γ ∉ Desingularization.AbsorbingWords.GenericWords.upperCentralSeriesMap (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y₀)) q := by
  have fL := S.L_fin (S.xi y₀)
  induction j generalizing q with
  | zero =>
    rw [Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup, Subgroup.closure_le, not_subset] at hm
    obtain ⟨γ, ⟨r, ℓ, i, rfl, a, b, h1, h2, h3⟩, hγ⟩ := hm
    refine ⟨Fin r, inferInstance, _, isBalanced_append_append_shapeInv _ (isBalanced_singleton_inr _), Desingularization.AbsorbingWords.GenericWords.isCommutatorShape_zero_blockWord hinf ℓ, a, b j₀, γ, h1, ?_, by
      rwa [← e, zero_add] at hγ⟩
    obtain ⟨γ', h'⟩ := Desingularization.AbsorbingWords.GenericWords.exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr (b j₀)) h1 trivial (R.rho_xi _ _)
    rw [h3.eq_of_runWord_base_eq h' (by
      rw [Desingularization.AbsorbingWords.GenericWords.runWord_conjugateWord, Desingularization.AbsorbingWords.GenericWords.runWord_conjugateWord]
      exact congrArg _ (R.rho_mv _ _ (Desingularization.AbsorbingWords.GenericWords.algebraicIndependent_defField_runWord_conjugatingWord fL (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_rfl) h1 h2)))]
    simp only [List.map_append, Desingularization.AbsorbingWords.GenericWords.instantiate_shapeInv, Desingularization.AbsorbingWords.GenericWords.instantiate_blockWord]
    exact h'
  | succ j ih =>
    obtain ⟨J, _, sh, -, hP, α, s, γ, h1, h2, h3⟩ := ih (q + 1) (by omega)
    obtain ⟨ν, l, -, p2, p3, -, p5⟩ := hP y₀ α h1
    have hγ : γ ∈ Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y₀) := by
      rw [h2.eq_of_runWord_eq (p5 s) fun _ _ => rfl]
      exact Desingularization.AbsorbingWords.GenericWords.iteratedCommutator_mem (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup_singleton_le (p3 s)) p2
    have f1 := fL.union (Desingularization.AbsorbingWords.GenericWords.isRkFinite_blockCoordinateRange α)
    have := mt (Desingularization.AbsorbingWords.GenericWords.mem_upperCentralSeriesMap_succ_of_commutator_mem (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup_eq_closure hinf (fun _ h => h) hG f1 subset_union_left) hγ) h3
    push Not at this
    obtain ⟨δ, ⟨r, ℓ, i, hi, a, b, g1, g2, g3⟩, hδ⟩ := this
    refine ⟨J ⊕ Fin r ⊕ Unit, inferInstance, Desingularization.AbsorbingWords.GenericWords.commutatorShape sh ℓ i, isBalanced_commutatorShape sh ℓ i, Desingularization.AbsorbingWords.GenericWords.isCommutatorShape_commutatorShape_succ hP hi,
      Sum.elim α (Sum.elim a fun _ => b), s, _, ?_, Desingularization.AbsorbingWords.GenericWords.isLegalLoop_commutatorShape h2 g3, hδ⟩
    exact (Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_sum_iff fL).2 ⟨h1, (Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_sum_iff f1).2 ⟨g1, Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_unit_iff.2 g2⟩⟩

lemma exists_isBalanced_hasNontrivialLoop_of_connectedNilpotent (hN : S.ConnectedNilpotent) : ∃ (m : ℕ) (J : Type) (_ : Fintype J) (sh : List (Desingularization.AbsorbingWords.GenericWords.ShapeLetter I J)),
    IsBalanced sh ∧ (∀ y, Desingularization.AbsorbingWords.GenericWords.HasCentralIteratedCommutators (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i₀} (S.xi y)) (Desingularization.AbsorbingWords.GenericWords.genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.xi y)) m) ∧
    Desingularization.AbsorbingWords.GenericWords.IsCommutatorShape R sh m ∧ Desingularization.AbsorbingWords.GenericWords.HasNontrivialLoop R sh := by
  obtain ⟨-, y₀, -⟩ := R.rho_ne
  obtain ⟨m, h1, h2⟩ := Desingularization.AbsorbingWords.GenericWords.exists_hasCentralIteratedCommutators_genericConjugateSubgroup (R := R) hinf hG hN y₀
  obtain ⟨J, _, sh, p0, p1, α, s, γ, p2, p3, p4⟩ := exists_isBalanced_isCommutatorShape_of_not_le hinf hG h2 m 0 rfl
  exact ⟨m, J, inferInstance, sh, p0, h1, p1, Desingularization.AbsorbingWords.GenericWords.hasNontrivialLoop_of_ne_one p2 p3 fun e => p4 (e ▸ one_mem _)⟩

end
end BalancedWord

open Desingularization.AbsorbingWords.GenericWords Desingularization.SemistableReduction.EquivariantActions.BalancedWord
universe u v w x

theorem existsBalancedCommutingShape_of_existsAbsorbingWord (hA : Desingularization.AbsorbingWords.ExistsAbsorbingWord.{u, v, w, x}) : ExistsBalancedCommutingShape.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf hG hN i₀ j₀ R
  obtain ⟨u, hu⟩ := hA k κ 𝒜 Y Ξ I N n S hinf hG
  obtain ⟨m, J, _, sh, hb, hg, hP, hT⟩ := exists_isBalanced_hasNontrivialLoop_of_connectedNilpotent (R := R) hinf hG hN
  obtain ⟨hP', hT'⟩ := Desingularization.AbsorbingWords.GenericWords.isCommutatorShape_conjugateShape hinf hG hP hT u.get
  let e := Fintype.equivFin (Fin u.length ⊕ J)
  obtain ⟨hP'', hT''⟩ := Desingularization.AbsorbingWords.GenericWords.isCommutatorShape_and_hasNontrivialLoop_reindex hP' hT' e
  refine ⟨_, (Desingularization.AbsorbingWords.GenericWords.conjugateShape u.get sh).map (Desingularization.AbsorbingWords.GenericWords.reindex e), isBalanced_map_reindex e (isBalanced_conjugateShape u.get hb), fun y α hα => ?_,
    fun i y c B hc hB hL hcB => ?_⟩
  · generalize (Desingularization.AbsorbingWords.GenericWords.conjugateShape u.get sh).map (Desingularization.AbsorbingWords.GenericWords.reindex e) = sh' at hP'' hT'' ⊢
    simp only [Desingularization.AbsorbingWords.GenericWords.evalShape_eq_runWord]
    obtain ⟨ν, l, h1, h2, h3, h4, h5⟩ := hP'' y α hα
    obtain ⟨g1, g2⟩ := hg y l h1 h2
    have ev1 : ∀ s z, S.xi z = S.xi y → Desingularization.AbsorbingWords.GenericWords.runWord R (sh'.map (Desingularization.AbsorbingWords.GenericWords.instantiate α s)) z = Desingularization.AbsorbingWords.iteratedCommutator (ν s) l z :=
      fun s z hz => ((h5 s).1 z hz).2.symm
    refine ⟨fun s => ⟨Desingularization.AbsorbingWords.GenericWords.isLegalShape_of_isLegalWord ((h5 s).1 y rfl).1, by rw [ev1 s y rfl, (h5 s).index_apply rfl]⟩,
      fun s t => ?_, ?_, fun β s t hβ => ?_, fun i b s hi hb => ?_⟩
    · rw [ev1 _ y rfl, ev1 t y rfl, ev1 s _ ((h5 t).index_apply rfl), h4, g2 _ (h3 s) _ (h3 t)]
      rfl
    · obtain ⟨s, γ, p1, p2⟩ := hT'' y α hα
      exact ⟨s, fun q => p2 (p1.eq_of_runWord_base_eq (w' := []) ⟨fun _ _ => ⟨trivial, rfl⟩, fun _ _ => rfl⟩ q)⟩
    · obtain ⟨ν', l', k1, k2, k3, -, k5⟩ := hP'' y β hβ
      rw [← ((k5 t).1 y rfl).2, ev1 s y rfl, ev1 s _ ((k5 t).index_apply rfl),
        ← ((k5 t).1 _ ((h5 s).index_apply rfl)).2]
      exact congrArg (· y) ((g1 _ (h3 s)).2 _ ((hg y l' k1 k2).1 _ (k3 t)).1).eq
    · have fL := S.L_fin (S.xi y)
      have b1 : Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) (Fin.elim0 : Fin 0 → Fin N → κ) :=
        algebraicIndependent_empty_type
      have b2 : Desingularization.AbsorbingWords.GenericWords.IsGenericOver k (S.L (S.xi y) ∪ Desingularization.AbsorbingWords.blockCoordinateRange (Fin.elim0 : Fin 0 → Fin N → κ)) b := by
        rw [Desingularization.AbsorbingWords.blockCoordinateRange, range_eq_empty, union_empty, Desingularization.AbsorbingWords.GenericWords.isGenericOver_intermediateField_iff]
        exact hb
      obtain ⟨δ, hδ⟩ := Desingularization.AbsorbingWords.GenericWords.exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := Fin.elim0) hi fL (Desingularization.AbsorbingWords.subset_closure_of_subset rfl subset_rfl) b1 b2
      have e1 : ∀ z, S.xi z = S.xi y → S.mv (i, true) b z = δ z := fun z hz => (hδ.1 z hz).2.symm
      rw [e1 y rfl, ev1 s y rfl, ev1 s _ (hδ.index_apply rfl), e1 _ ((h5 s).index_apply rfl)]
      exact congrArg (· y) ((g1 _ (h3 s)).2 δ
        (Subgroup.subset_closure ⟨0, _, i, hi, _, b, b1, b2, hδ⟩)).eq
  · simp only [Desingularization.AbsorbingWords.GenericWords.evalShape_eq_runWord, Desingularization.AbsorbingWords.GenericWords.instantiate_reindex]
    have key : ∀ (a : Fin u.length → Fin N → κ) (β : J → Fin N → κ), Desingularization.AbsorbingWords.IsGenericFamilyOver k B β →
        Desingularization.AbsorbingWords.IsGenericFamilyOver k (B ∪ Desingularization.AbsorbingWords.blockCoordinateRange β) a → Desingularization.AbsorbingWords.IsGenericFamilyOver k B (Sum.elim a β) := fun a β h1 h2 =>
      (Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_sum_iff_inr_and_inl_union hB).2 ⟨h1, h2⟩
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · have h0 := Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_comp hα e.injective
      obtain ⟨h1, h2⟩ := (Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_sum_iff_inr_and_inl_union hB).1 h0
      obtain ⟨a, a1, a2⟩ := (hu i y c _ hc (hB.union (Desingularization.AbsorbingWords.GenericWords.isRkFinite_blockCoordinateRange _)) (hL.trans subset_union_left)
        (hcB.trans subset_union_left)).2 _ h2
      refine ⟨_, Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_comp (key a _ h1 a1) e.symm.injective, fun s y' hy => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact Desingularization.AbsorbingWords.GenericWords.runWord_conjugateShape_move hP hc hB hL hcB h0 (key a _ h1 a1) rfl
        (fun z hz => by rw [← Desingularization.AbsorbingWords.GenericWords.evalWord_eq_runWord_conjugatingWord, ← Desingularization.AbsorbingWords.GenericWords.evalWord_eq_runWord_conjugatingWord]; exact a2 z hz) s y' hy
    · have h0 := Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_comp hα e.injective
      obtain ⟨h1, h2⟩ := (Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_sum_iff_inr_and_inl_union hB).1 h0
      obtain ⟨a, a1, a2⟩ := (hu i y c _ hc (hB.union (Desingularization.AbsorbingWords.GenericWords.isRkFinite_blockCoordinateRange _)) (hL.trans subset_union_left)
        (hcB.trans subset_union_left)).1 _ h2
      refine ⟨_, Desingularization.AbsorbingWords.GenericWords.isGenericFamilyOver_comp (key a _ h1 a1) e.symm.injective, fun s y' hy => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact Desingularization.AbsorbingWords.GenericWords.runWord_conjugateShape_move hP hc hB hL hcB (key a _ h1 a1) h0 rfl
        (fun z hz => by rw [← Desingularization.AbsorbingWords.GenericWords.evalWord_eq_runWord_conjugatingWord, ← Desingularization.AbsorbingWords.GenericWords.evalWord_eq_runWord_conjugatingWord]; exact a2 z hz) s y' hy

theorem existsBalancedCommutingShape : ExistsBalancedCommutingShape.{u, v, w, x} := existsBalancedCommutingShape_of_existsAbsorbingWord Desingularization.AbsorbingWords.existsAbsorbingWord

end Desingularization.SemistableReduction.EquivariantActions
