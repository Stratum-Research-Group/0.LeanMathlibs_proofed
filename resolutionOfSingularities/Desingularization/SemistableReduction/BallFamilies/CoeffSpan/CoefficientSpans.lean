import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanComposeList
import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def AbsorbsWord (R : Subalgebra k K) (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) : Prop :=
  ∀ p ∈ l, ∀ X : Set K, Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X ∧
    Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ X) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X

theorem span_span_self (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  show ((Submodule.span R (Submodule.span R S : Set K) : Submodule R K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

theorem span_coeffSpan_eq (R : Subalgebra k K) {σ : Type} (τ : K → MvPowerSeries σ K) (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ S) = Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ S := Desingularization.SemistableReduction.BallFamilies.CoeffSpan.span_span_self R _

theorem coeffSpan_word_span {R : Subalgebra k K} :
    ∀ l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K), (∀ p ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K)) → ∀ S : Set K,
      Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (_root_.Desingularization.LogRegularModels.spanIn R S) = Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ S
  | [], _, S => by rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_nil, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_nil, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.span_span_self]
  | q :: l, hk, S => by
    have hq := hk q (List.mem_cons_self ..)
    rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons q l hq, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons q l hq,
      Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_span l (fun s hs => hk s (List.mem_cons_of_mem _ hs)) S]

theorem coeffSpan_doubleCoord_word {R : Subalgebra k K} (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (hk : ∀ p ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K))
    {σ : Type} (τ : K → MvPowerSeries σ K) (X : Set K) :
    Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ τ) X = Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R τ X) := by
  show _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallFamilies.coeffSet (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ τ) X) = Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (_root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallFamilies.coeffSet τ X))
  rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_span l hk, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSet_compExpand]
  rfl

theorem noConstant_of_coeffs_bot {R : Subalgebra k K} {σ σ' : Type} {c : σ → MvPowerSeries σ' K}
    (h : ∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (c i) ∧ constantCoeff (c i) = 0) :
    Desingularization.SemistableReduction.BallFamilies.HasZeroConstantCoeffIn (R : Set K) c :=
  fun i => ⟨fun d => bot_le (a := R) ((h i).1 d), (h i).2⟩

theorem coeffSpan_absorb_of_absorbs {R : Subalgebra k K} (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) (hk : ∀ p ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K))
    (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (hp : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K)) (ha : _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs l p) (X : Set K) :
    Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X ∧
      Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ X) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ X := by
  have := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).fin
  obtain ⟨⟨φ, hφ, hφe⟩, ⟨φ', hφ', hφ'e⟩⟩ := ha
  constructor
  · rw [← Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_compExpand p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ hp]
    exact Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_subst_subset (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.noConstant_of_coeffs_bot hφ') hφ'e
  · rw [← Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_doubleCoord_word l hk p.τ X]
    exact Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_subst_subset (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.noConstant_of_coeffs_bot hφ) hφe

theorem coeffSpan_word_append {R : Subalgebra k K} :
    ∀ l₁ l₂ : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K), (∀ p ∈ l₁, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K)) → ∀ X : Set K,
      Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList (l₁ ++ l₂)).τ X = Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l₁).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l₂).τ X)
  | [], l₂, _, X => by rw [List.nil_append, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_nil, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.span_coeffSpan_eq]
  | q :: l₁, l₂, hk, X => by
    have hq := hk q (List.mem_cons_self ..)
    rw [List.cons_append, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons q _ hq, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons q _ hq,
      Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_append l₁ l₂ (fun s hs => hk s (List.mem_cons_of_mem _ hs)) X]

theorem coeffSpan_commute_past_word {R : Subalgebra k K} (q : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (hq : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs q.τ (R : Set K)) :
    ∀ l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K), (∀ r ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs r.τ (R : Set K)) → (∀ r ∈ l, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R r q) → ∀ Y : Set K,
      Desingularization.SemistableReduction.BallFamilies.coeffSpan R q.τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ Y) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R q.τ Y)
  | [], _, _, Y => by rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_nil, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_nil, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_span q hq, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.span_coeffSpan q hq]
  | r :: l, hk, hc, Y => by
    have hr := hk r (List.mem_cons_self ..)
    rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons r l hr, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_cons r l hr]
    refine subset_trans (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_comm_subset r.τ q.τ hr hq (hc r (List.mem_cons_self ..))) ?_
    exact Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_mono (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_commute_past_word q hq l (fun s hs => hk s (List.mem_cons_of_mem _ hs))
      (fun s hs => hc s (List.mem_cons_of_mem _ hs)) Y)

theorem absorbsWord_append {R : Subalgebra k K} (l₁ l₂ : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (hh : ∀ p ∈ l₁ ++ l₂, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) (h₁ : Desingularization.SemistableReduction.BallFamilies.CoeffSpan.AbsorbsWord R l₁)
    (h₂ : l₂.Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes R)) (hx : ∀ p ∈ l₁, ∀ q ∈ l₂, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes R p q) : Desingularization.SemistableReduction.BallFamilies.CoeffSpan.AbsorbsWord R (l₁ ++ l₂) := by
  have hk₁ : ∀ p ∈ l₁, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) := fun p hp => (hh p (List.mem_append_left _ hp)).1
  have hh₂ : ∀ p ∈ l₂, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_append_right _ hp)
  have hk₂ : ∀ p ∈ l₂, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) := fun p hp => (hh₂ p hp).1
  intro p hp X
  rw [Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_append l₁ l₂ hk₁, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_word_append l₁ l₂ hk₁]
  rcases List.mem_append.mp hp with hp | hp
  · refine ⟨(h₁ p hp _).1, ?_⟩
    exact subset_trans (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_mono (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_coeffSpan_subset_of_commutes p (hk₁ p hp) l₂ hk₂ (hx p hp) X)) (h₁ p hp _).2
  · refine ⟨?_, Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_mono (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_coeffSpan_subset_of_mem l₂ hh₂ h₂ p hp X)⟩
    exact subset_trans (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_commute_past_word p (hk₂ p hp) l₁ hk₁ (fun r hr => hx r hr p hp) _)
      (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_mono (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_coeffSpan_composeList_subset_of_mem l₂ hh₂ h₂ p hp X))

theorem absorbsWord_singleton {R : Subalgebra k K} (p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)
    (hp : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) : Desingularization.SemistableReduction.BallFamilies.CoeffSpan.AbsorbsWord R [p] := by
  have hh : ∀ r ∈ [p], Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs r.τ (R : Set K) ∧ r.T ∈ R ∧ r.IsGroupLaw := by
    intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    exact hp
  intro q hq X
  exact ⟨Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_coeffSpan_composeList_subset_of_mem [p] hh (List.pairwise_singleton _ _) q hq X,
    Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_composeList_coeffSpan_subset_of_mem [p] hh (List.pairwise_singleton _ _) q hq X⟩

theorem absorbsWord_take_block {R : Subalgebra k K} (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (hh : ∀ p ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw) {b : ℕ} (hw : _root_.Desingularization.SemistableReduction.BallPresentations.IsAdmissibleWord R b l) :
    Desingularization.SemistableReduction.BallFamilies.CoeffSpan.AbsorbsWord R (l.take (b + 1)) := by
  have hh' : ∀ p ∈ l.take (b + 1), Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ (R : Set K) ∧ p.T ∈ R ∧ p.IsGroupLaw :=
    fun p hp => hh p (List.mem_of_mem_take hp)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · cases l with
    | nil => intro p hp; simp at hp
    | cons q l =>
      show Desingularization.SemistableReduction.BallFamilies.CoeffSpan.AbsorbsWord R [q]
      exact Desingularization.SemistableReduction.BallFamilies.CoeffSpan.absorbsWord_singleton q (hh q (List.mem_cons_self ..))
  · intro p hp X
    exact Desingularization.SemistableReduction.BallFamilies.CoeffSpan.coeffSpan_absorb_of_absorbs _ (fun r hr => (hh' r hr).1) p (hh' p hp).1 (hw.2.2 hb p hp) X

theorem coeffSpan_word_absorbs : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, _root_.Desingularization.SemistableReduction.BallPresentations.IsAdmissibleWord R b l → ∀ p ∈ l,
    Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ I) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ I ∧ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ (Desingularization.SemistableReduction.BallFamilies.coeffSpan R p.τ I) ⊆ Desingularization.SemistableReduction.BallFamilies.coeffSpan R (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ I := by
  intro K _ _ R l I hh b hw p hp
  have key := Desingularization.SemistableReduction.BallFamilies.CoeffSpan.absorbsWord_append (l.take (b + 1)) (l.drop (b + 1))
    (by rw [List.take_append_drop]; exact hh) (Desingularization.SemistableReduction.BallFamilies.CoeffSpan.absorbsWord_take_block l hh hw) hw.1 hw.2.1
  rw [List.take_append_drop] at key
  exact key p hp I

end Desingularization.SemistableReduction.BallFamilies.CoeffSpan
