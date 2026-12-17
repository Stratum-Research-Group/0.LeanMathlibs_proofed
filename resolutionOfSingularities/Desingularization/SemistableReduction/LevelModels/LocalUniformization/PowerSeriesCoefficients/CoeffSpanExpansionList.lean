import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpanGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem commutesUpToSubstitution_of_commuteUpToSubstitution {R : Subalgebra vk.integer K} {p q : LocalPresentation vk K} (h : CommuteUpToSubstitution R p q) : CommutesUpToSubstitution R p.τ q.τ := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, fun i => (h1 i).2, h2, h3⟩

theorem coeffSpan_expansionOfList_nil {R : Subalgebra vk.integer K} (X : Set K) : coeffSpan R (expansionOfList ([] : List (LocalPresentation vk K))).τ X = span R X := by
  show span R (coeffSet (fun f => (C f : MvPowerSeries Empty K)) X) = span R X
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    have : d = 0 := by ext i; exact i.elim
    subst this
    rw [coeff_zero_C]
    exact hf
  · intro f hf
    exact ⟨f, hf, 0, by rw [coeff_zero_C]⟩

theorem coeffSpan_expansionOfList_cons {R : Subalgebra vk.integer K} (q : LocalPresentation vk K) (l : List (LocalPresentation vk K)) (hq : MapsCoeffsInto q.τ (R : Set K))
    (X : Set K) : coeffSpan R (expansionOfList (q :: l)).τ X = coeffSpan R q.τ (coeffSpan R (expansionOfList l).τ X) :=
  coeffSpan_composeExpansions_eq q.τ (expansionOfList l).τ hq

theorem coeffSpan_span_eq {R : Subalgebra vk.integer K} (q : LocalPresentation vk K) (hq : MapsCoeffsInto q.τ (R : Set K)) (X : Set K) :
    coeffSpan R q.τ (span R X) = coeffSpan R q.τ X := (coeffSpan_span_of_le q.τ hq le_rfl).1

theorem span_coeffSpan_eq {R : Subalgebra vk.integer K} (q : LocalPresentation vk K) (hq : MapsCoeffsInto q.τ (R : Set K)) (X : Set K) :
    span R (coeffSpan R q.τ X) = coeffSpan R q.τ X := (coeffSpan_span_of_le q.τ hq le_rfl).2

theorem coeffSpan_expansionOfList_coeffSpan_subset_of_commute {R : Subalgebra vk.integer K} (q : LocalPresentation vk K) (hq : MapsCoeffsInto q.τ (R : Set K)) :
    ∀ l : List (LocalPresentation vk K), (∀ r ∈ l, MapsCoeffsInto r.τ (R : Set K)) → (∀ r ∈ l, CommuteUpToSubstitution R q r) → ∀ X : Set K,
      coeffSpan R (expansionOfList l).τ (coeffSpan R q.τ X) ⊆ coeffSpan R q.τ (coeffSpan R (expansionOfList l).τ X)
  | [], _, _, X => by rw [coeffSpan_expansionOfList_nil, coeffSpan_expansionOfList_nil, span_coeffSpan_eq q hq, coeffSpan_span_eq q hq]
  | r :: l, hk, hc, X => by
    have hr := hk r (List.mem_cons_self ..)
    rw [coeffSpan_expansionOfList_cons r l hr, coeffSpan_expansionOfList_cons r l hr]
    refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_expansionOfList_coeffSpan_subset_of_commute q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) X)) ?_
    exact coeffSpan_comm_of_commutesUpToSubstitution q.τ r.τ hq hr (commutesUpToSubstitution_of_commuteUpToSubstitution (hc r (List.mem_cons_self ..)))

theorem coeffSpan_coeffSpan_expansionOfList_subset {R : Subalgebra vk.integer K} :
    ∀ l : List (LocalPresentation vk K), (∀ p ∈ l, MapsCoeffsInto p.τ (R : Set K) ∧ p.T ∈ R ∧ p.HasGroupLaw) → l.Pairwise (CommuteUpToSubstitution R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R p.τ (coeffSpan R (expansionOfList l).τ X) ⊆ coeffSpan R (expansionOfList l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_expansionOfList_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact coeffSpan_coeffSpan_subset_of_hasGroupLaw p hq.1 hq.2.1 hq.2.2
    · have hpk := (hh p (List.mem_cons_of_mem _ hp')).1
      refine subset_trans (coeffSpan_comm_of_commutesUpToSubstitution q.τ p.τ hq.1 hpk (commutesUpToSubstitution_of_commuteUpToSubstitution (hpw.1 p hp'))) ?_
      exact coeffSpan_subset_coeffSpan (coeffSpan_coeffSpan_expansionOfList_subset l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_expansionOfList_coeffSpan_subset {R : Subalgebra vk.integer K} :
    ∀ l : List (LocalPresentation vk K), (∀ p ∈ l, MapsCoeffsInto p.τ (R : Set K) ∧ p.T ∈ R ∧ p.HasGroupLaw) → l.Pairwise (CommuteUpToSubstitution R) →
      ∀ p ∈ l, ∀ X : Set K, coeffSpan R (expansionOfList l).τ (coeffSpan R p.τ X) ⊆ coeffSpan R (expansionOfList l).τ X
  | [], _, _, p, hp, _ => absurd hp List.not_mem_nil
  | q :: l, hh, hpw, p, hp, X => by
    have hq := hh q (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hpw
    rw [coeffSpan_expansionOfList_cons q l hq.1, coeffSpan_expansionOfList_cons q l hq.1]
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine subset_trans (coeffSpan_subset_coeffSpan (coeffSpan_expansionOfList_coeffSpan_subset_of_commute p hq.1 l (fun s hs => (hh s (List.mem_cons_of_mem _ hs)).1)
        hpw.1 X)) ?_
      exact coeffSpan_coeffSpan_subset_of_hasGroupLaw p hq.1 hq.2.1 hq.2.2
    · exact coeffSpan_subset_coeffSpan (coeffSpan_expansionOfList_coeffSpan_subset l (fun s hs => hh s (List.mem_cons_of_mem _ hs)) hpw.2 p hp' X)

theorem coeffSpan_expansionOfList_subset_of_forall₂ {R : Subalgebra vk.integer K} (l l' : List (LocalPresentation vk K))
    (h : List.Forall₂ (fun p p' : LocalPresentation vk K => MapsCoeffsInto p.τ (R : Set K) ∧ MapsCoeffsInto p'.τ (R : Set K) ∧
      ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l') :
    ∀ I, coeffSpan R (expansionOfList l').τ I ⊆ coeffSpan R (expansionOfList l).τ I := by
  induction h with
  | nil => intro I; exact subset_rfl
  | cons hpp _ ih =>
    intro I
    rw [coeffSpan_expansionOfList_cons _ _ hpp.1, coeffSpan_expansionOfList_cons _ _ hpp.2.1]
    exact subset_trans (coeffSpan_subset_coeffSpan (ih I)) (hpp.2.2 _)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
