import Desingularization.WeakFactorization.Fans.ProjectionDesingularization.GeneratorWeights
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.ProjectionDesingularization
open Desingularization.WeakFactorization

variable {m : ℕ}

private lemma natProfile_le_of_count_le {h R R' K : ℕ} (hR : R ≤ R') :
    natProfile h R K ≤ natProfile h R' K := by
  unfold natProfile
  simp only [Prod.Lex.toLex_le_toLex]
  by_cases h1 : R ≤ 1 <;> by_cases h2 : R' ≤ 1 <;> by_cases hK : K = 0 <;> simp [h1, h2, hK] <;> omega

theorem coneProfile_support_le (hX : MultiplicityExchangeFormula) {κ : Finset (Fin (m + 1) → ℤ)} (hind : RatLinearIndependent κ) (hpr : ∀ u ∈ κ, projInt u ≠ 0)
    {r : (Fin (m + 1) → ℤ) → ℚ} (hr : IsProjectedRelation κ r) : coneInvariant (κ.filter (fun x => r x ≠ 0)) ≤ coneInvariant κ := by
  classical
  set η := κ.filter (fun x => r x ≠ 0) with hηdef
  have hηsub : η ⊆ κ := Finset.filter_subset _ _
  have hindη : RatLinearIndependent η := hind.mono hηsub
  have hprη : ∀ u ∈ η, projInt u ≠ 0 := fun u hu => hpr u (hηsub hu)
  have hrη : IsProjectedRelation η r := by
    obtain ⟨⟨u, hu, hru⟩, hsum⟩ := hr
    refine ⟨⟨u, Finset.mem_filter.2 ⟨hu, hru⟩, hru⟩, ?_⟩
    rw [hηdef, Finset.sum_filter]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hsum
    by_cases h : r x = 0 <;> simp [h]
  have hmon : MultiplicityMonotone := multiplicity_monotone
  have hle : ∀ x ∈ η, generatorWeight η x ≤ generatorWeight κ x := by
    intro x hx
    have hxK : x ∈ κ := hηsub hx
    have hrx : r x ≠ 0 := (Finset.mem_filter.1 hx).2
    rw [generatorWeight.eq_1, generatorWeight.eq_1]
    exact hmon m _ _ (Finset.erase_subset_erase x hηsub)
      (projectionIndependent_erase hind hpr hr hxK hrx)
  rw [coneProfile_eq_generatorWeight hindη hprη hrη, coneProfile_eq_generatorWeight hind hpr hr]
  have hsup : η.sup (generatorWeight η) ≤ κ.sup (generatorWeight κ) :=
    Finset.sup_le fun x hx => (hle x hx).trans (Finset.le_sup (hηsub hx))
  rcases lt_or_eq_of_le hsup with hlt | heq
  · exact le_of_lt (natProfile_lt_of_lt hlt)
  · have hK1 : η.filter (fun x => generatorWeight η x ≠ 0) = η :=
      Finset.filter_true_of_mem fun x hx =>
        (generatorWeight_ne_zero_iff hindη hprη hrη hx).2 (Finset.mem_filter.1 hx).2
    have hK2 : κ.filter (fun x => generatorWeight κ x ≠ 0) = η := by
      rw [hηdef]
      exact Finset.filter_congr fun x hx => generatorWeight_ne_zero_iff hind hpr hr hx
    have hR : (η.filter (fun x => generatorWeight η x = η.sup (generatorWeight η))).card ≤
        (κ.filter (fun x => generatorWeight κ x = κ.sup (generatorWeight κ))).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxη, hxeq⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨hηsub hxη, le_antisymm (Finset.le_sup (hηsub hxη)) ?_⟩
      rw [← heq, ← hxeq]
      exact hle x hxη
    rw [hK1, hK2]
    exact (natProfile_le_of_count_le hR).trans_eq (by rw [heq])

end Desingularization.WeakFactorization.Fans.ProjectionDesingularization
