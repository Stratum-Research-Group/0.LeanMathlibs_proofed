import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.StatementDefinitionsSupplement
open TopologicalSpace Order

universe u

namespace Desingularization.FunctorialResolution.KrullDimensionDrop

variable {X : Type u} [TopologicalSpace X]

def irreducibleClosure (x : X) : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem irreducibleClosure_lt_of_specializes [T0Space X] {x η : X} (h : x ⤳ η) (hne : x ≠ η) : irreducibleClosure η < irreducibleClosure x := by
  have hsub : closure ({η} : Set X) ⊆ closure {x} := specializes_iff_closure_subset.mp h
  refine lt_of_le_of_ne ?_ ?_
  · exact SetLike.coe_subset_coe.mp hsub
  · intro heq
    apply hne
    have hc : closure ({η} : Set X) = closure {x} :=
      congrArg (fun s : IrreducibleCloseds X => (s : Set X)) heq
    have h' : η ⤳ x := specializes_iff_closure_subset.mpr hc.ge
    exact (h.antisymm h').eq

theorem exists_generalization_not_mem [NoetherianSpace X] [QuasiSober X] {S : Set X} (hS : IsClosed S) (hi : interior S = ∅)
    (η : X) : ∃ g, g ∉ S ∧ g ⤳ η := by
  have hZ : irreducibleComponent η ∈ irreducibleComponents X :=
    irreducibleComponent_mem_irreducibleComponents η
  have hg : IsGenericPoint hZ.1.genericPoint (irreducibleComponent η) := by
    have h0 := hZ.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents _ hZ).closure_eq] at h0
  refine ⟨hZ.1.genericPoint, fun hgS => ?_, hg.specializes mem_irreducibleComponent⟩
  have hZS : irreducibleComponent η ⊆ S := (hg.mem_closed_set_iff hS).mp hgS
  obtain ⟨o, ho, hne, hoZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZ
  have hoi : o ⊆ interior S := interior_maximal (hoZ.trans hZS) ho
  rw [hi] at hoi
  exact hne.ne_empty (Set.subset_empty_iff.mp hoi)

private theorem exists_ltSeries_of_mem_aux [NoetherianSpace X] [QuasiSober X] [T0Space X]
    (S : ℕ → Set X) (hc : ∀ j, IsClosed (S j)) (hi : interior (S 0) = ∅)
    (hs : ∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) :
    ∀ (j : ℕ) (ξ : X), ξ ∈ S j →
      ∃ p : LTSeries (IrreducibleCloseds X), p.length = j + 1 ∧ p.head = irreducibleClosure ξ := by
  intro j
  induction j with
  | zero =>
    intro ξ hξ
    obtain ⟨g, hgS, hg⟩ := exists_generalization_not_mem (hc 0) hi ξ
    have hne : g ≠ ξ := fun h => hgS (h ▸ hξ)
    refine ⟨RelSeries.cons (RelSeries.singleton _ (irreducibleClosure g)) (irreducibleClosure ξ) ?_, ?_, ?_⟩
    · exact irreducibleClosure_lt_of_specializes hg hne
    · rfl
    · exact RelSeries.head_cons _ _ _
  | succ j ih =>
    intro ξ hξ
    obtain ⟨x, hx, hxξ, hne⟩ : ∃ x ∈ S j, x ⤳ ξ ∧ x ≠ ξ := by
      by_contra hcon
      push Not at hcon
      exact (hs j).2 ξ ((hs j).1 hξ) hcon hξ
    obtain ⟨p, hp, hhead⟩ := ih x hx
    refine ⟨RelSeries.cons p (irreducibleClosure ξ) ?_, ?_, ?_⟩
    · rw [hhead]
      exact irreducibleClosure_lt_of_specializes hxξ hne
    · simp [hp]
    · simp

theorem dimension_drop_of_t0Space (X : Type u) [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X] [T0Space X]
    (S : ℕ → Set X) (hc : ∀ j, IsClosed (S j)) (hi : interior (S 0) = ∅)
    (hs : ∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) :
    ∀ j : ℕ, topologicalKrullDim X ≤ (j : WithBot ℕ∞) → S j = ∅ := by
  intro j hj
  by_contra hne
  obtain ⟨ξ, hξ⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨p, hp, -⟩ := exists_ltSeries_of_mem_aux S hc hi hs j ξ hξ
  have h1 : ((j + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    rw [← hp]
    exact p.length_le_krullDim
  have h2 := h1.trans hj
  norm_cast at h2
  omega

theorem dimension_drop : Desingularization.FunctorialResolution.Ingredients.DescendingChainDimensionBound.{u} := by
  unfold Desingularization.FunctorialResolution.Ingredients.DescendingChainDimensionBound
  intro X _ _ _ _
  exact dimension_drop_of_t0Space X

end Desingularization.FunctorialResolution.KrullDimensionDrop
