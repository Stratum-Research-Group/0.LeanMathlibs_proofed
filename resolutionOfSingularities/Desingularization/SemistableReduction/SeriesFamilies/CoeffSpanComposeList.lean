import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffSpan_composeList_nil {R : Subalgebra k K} (X : Set K) : coeffSpan R (composeList ([] : List (LocalPresentation k K))).τ X = Desingularization.LogRegularModels.spanIn R X := by
  show Desingularization.LogRegularModels.spanIn R (coeffSet (fun f => (C f : MvPowerSeries Empty K)) X) = Desingularization.LogRegularModels.spanIn R X
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    have : d = 0 := by ext i; exact i.elim
    subst this
    rw [coeff_zero_C]
    exact hf
  · intro f hf
    exact ⟨f, hf, 0, by rw [coeff_zero_C]⟩

theorem coeffSpan_composeList_cons {R : Subalgebra k K} (q : LocalPresentation k K) (l : List (LocalPresentation k K)) (hq : PreservesCoeffs q.τ (R : Set K))
    (X : Set K) : coeffSpan R (composeList (q :: l)).τ X = coeffSpan R q.τ (coeffSpan R (composeList l).τ X) :=
  coeffSpan_compExpand q.τ (composeList l).τ hq

theorem coeffSpan_span {R : Subalgebra k K} (q : LocalPresentation k K) (hq : PreservesCoeffs q.τ (R : Set K)) (X : Set K) :
    coeffSpan R q.τ (Desingularization.LogRegularModels.spanIn R X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq q.τ hq le_rfl).1

theorem span_coeffSpan {R : Subalgebra k K} (q : LocalPresentation k K) (hq : PreservesCoeffs q.τ (R : Set K)) (X : Set K) :
    Desingularization.LogRegularModels.spanIn R (coeffSpan R q.τ X) = coeffSpan R q.τ X := (coeffSpan_spanIn_eq q.τ hq le_rfl).2

theorem coeffSpan_composeList_coeffSpan_subset_of_commutes {R : Subalgebra k K} (q : LocalPresentation k K) (hq : PreservesCoeffs q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation k K), (∀ r ∈ l, PreservesCoeffs r.τ (R : Set K)) → (∀ r ∈ l, Commutes R q r) → ∀ X : Set K,
      coeffSpan R (composeList l).τ (coeffSpan R q.τ X) ⊆ coeffSpan R q.τ (coeffSpan R (composeList l).τ X)
  | [], _, _, X => by rw [coeffSpan_composeList_nil, coeffSpan_composeList_nil, span_coeffSpan q hq, coeffSpan_span q hq]
  | r :: l, hk, hc, X => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_composeList_cons r l hr, coeffSpan_composeList_cons r l hr]
    refine subset_trans (coeffSpan_mono (coeffSpan_composeList_coeffSpan_subset_of_commutes q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) X)) ?_
    exact coeffSpan_comm_subset q.τ r.τ hq hr (hc r (List.mem_cons_self ..))

theorem coeffSpan_coeffSpan_composeList_subset_of_mem {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (Commutes R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (composeList l).τ X) ⊆ coeffSpan R (composeList l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_composeList_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · have hpk := (hh p (List.mem_cons_of_mem _ hp')).1
      refine subset_trans (coeffSpan_comm_subset q.τ p.τ hq.1 hpk (hpw.1 p hp')) ?_
      exact coeffSpan_mono (coeffSpan_coeffSpan_composeList_subset_of_mem l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_composeList_coeffSpan_subset_of_mem {R : Subalgebra k K} :
    ∀ l : List (LocalPresentation k K), (∀ p ∈ l, PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (Commutes R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R (composeList l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (composeList l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_composeList_cons q l hq.1, coeffSpan_composeList_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine subset_trans (coeffSpan_mono (coeffSpan_composeList_coeffSpan_subset_of_commutes p hq.1 l (fun s hs => (hh s (List.mem_cons_of_mem _ hs)).1)
        hpw.1 X)) ?_
      exact coeffSpan_coeffSpan_subset_of_isGroupLaw p hq.1 hq.2.1 hq.2.2
    · exact coeffSpan_mono (coeffSpan_composeList_coeffSpan_subset_of_mem l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_composeList_mono_of_forall₂ {R : Subalgebra k K} (l l' : List (LocalPresentation k K))
    (h : List.Forall₂ (fun p p' : LocalPresentation k K => PreservesCoeffs p.τ (R : Set K) ∧ PreservesCoeffs p'.τ (R : Set K) ∧
      ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l') :
    ∀ I, coeffSpan R (composeList l').τ I ⊆ coeffSpan R (composeList l).τ I := by
  induction h with
  | nil => intro I; exact subset_rfl
  | cons hpp _ ih =>
    intro I
    rw [coeffSpan_composeList_cons _ _ hpp.1, coeffSpan_composeList_cons _ _ hpp.2.1]
    exact subset_trans (coeffSpan_mono (ih I)) (hpp.2.2 _)

end Desingularization.SemistableReduction.BallFamilies.CoeffSpan
