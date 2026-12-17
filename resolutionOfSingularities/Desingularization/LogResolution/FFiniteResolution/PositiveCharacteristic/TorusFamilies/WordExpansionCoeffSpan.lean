import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffSpanGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffSpan_wordExpansion_nil {R : Subalgebra k K} (X : Set K) : coeffSpan R (wordExpansion ([] : List (LocalPresentation k K))).τ X = spanIn R X := by
  show spanIn R (coeffSet (fun f => (C f : MvPowerSeries Empty K)) X) = spanIn R X
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    have : d = 0 := by ext i; exact i.elim
    subst this
    rw [coeff_zero_C]
    exact hf
  · intro f hf
    exact ⟨f, hf, 0, by rw [coeff_zero_C]⟩

theorem coeffSpan_wordExpansion_cons {R : Subalgebra k K} (q : LocalPresentation k K) (l : List (LocalPresentation k K)) (hq : Preserves q.τ (R : Set K))
    (X : Set K) : coeffSpan R (wordExpansion (q :: l)).τ X = coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ X) :=
  coeffSpan_compExpansion_eq_coeffSpan_coeffSpan q.τ (wordExpansion l).τ hq

theorem coeffSpan_expansion_spanIn {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) (X : Set K) :
    coeffSpan R q.τ (spanIn R X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq_of_le_of_preserves q.τ hq le_rfl).1

theorem spanIn_coeffSpan_expansion {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) (X : Set K) :
    spanIn R (coeffSpan R q.τ X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq_of_le_of_preserves q.τ hq le_rfl).2

theorem coeffSpan_wordExpansion_coeffSpan_subset {R : Subalgebra k K} (q : LocalPresentation k K) (hq : Preserves q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation k K), (∀ r ∈ l, Preserves r.τ (R : Set K)) → (∀ r ∈ l, PresentationsCommute R q r) → ∀ X : Set K,
      coeffSpan R (wordExpansion l).τ (coeffSpan R q.τ X) ⊆ coeffSpan R q.τ (coeffSpan R (wordExpansion l).τ X)
  | [], _, _, X => by rw [coeffSpan_wordExpansion_nil, coeffSpan_wordExpansion_nil, spanIn_coeffSpan_expansion q hq, coeffSpan_expansion_spanIn q hq]
  | r :: l, hk, hc, X => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_wordExpansion_cons r l hr, coeffSpan_wordExpansion_cons r l hr]
    refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) X)) ?_
    exact coeffSpan_coeffSpan_subset_swap q.τ r.τ hq hr (hc r (List.mem_cons_self ..))

theorem coeffSpan_wordExpansion_absorbs_left {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (PresentationsCommute R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ X) ⊆ coeffSpan R (wordExpansion l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_wordExpansion_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · have hpk := (hh p (List.mem_cons_of_mem _ hp')).1
      refine subset_trans (coeffSpan_coeffSpan_subset_swap q.τ p.τ hq.1 hpk (hpw.1 p hp')) ?_
      exact coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_left l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_wordExpansion_absorbs_right {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, Preserves p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (PresentationsCommute R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (wordExpansion l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_wordExpansion_cons q l hq.1, coeffSpan_wordExpansion_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_coeffSpan_subset p hq.1 l (fun s hs => (hh s (List.mem_cons_of_mem _ hs)).1)
        hpw.1 X)) ?_
      exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · exact coeffSpan_subset_coeffSpan (coeffSpan_wordExpansion_absorbs_right l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_wordExpansion_subset_of_pointwise {R : Subalgebra k K} (l l' : List (LocalPresentation k K))
    (h : List.Forall₂ (fun p p' : LocalPresentation k K => Preserves p.τ (R : Set K) ∧ Preserves p'.τ (R : Set K) ∧
      ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l') :
    ∀ I, coeffSpan R (wordExpansion l').τ I ⊆ coeffSpan R (wordExpansion l).τ I := by
  induction h with
  | nil => intro I; exact subset_rfl
  | cons hpp _ ih =>
    intro I
    rw [coeffSpan_wordExpansion_cons _ _ hpp.1, coeffSpan_wordExpansion_cons _ _ hpp.2.1]
    exact subset_trans (coeffSpan_subset_coeffSpan (ih I)) (hpp.2.2 _)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
