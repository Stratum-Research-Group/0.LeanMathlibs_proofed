import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpanComposeList
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k]

theorem subset_coeffSpan_of_isDeformation_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsDeformation τ →
    I ⊆ coeffSpan R τ I :=
  fun h => subset_coeffSpan_of_isDeformation h

theorem coeffSpan_mono_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun h => coeffSpan_mono h

theorem coeffSpan_spanIn_eq_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra k K} (τ : SeriesAlgHom k K σ) {S : Set K}, PreservesCoeffs τ R' → R ≤ R' →
    coeffSpan R' τ (Desingularization.LogRegularModels.spanIn R' S) = coeffSpan R' τ S ∧ Desingularization.LogRegularModels.spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S := by
  intros
  apply coeffSpan_spanIn_eq <;> assumption

theorem coeffSpan_compExpand_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} (τ₁ : SeriesAlgHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, PreservesCoeffs τ₁ R → coeffSpan R (compExpand τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  intros
  apply coeffSpan_compExpand <;> assumption

theorem coeffSpan_subst_subset_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasZeroConstantCoeffIn R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I :=
  fun hc h => coeffSpan_subst_subset hc h

theorem coeffSpan_comm_subset_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : SeriesAlgHom k K σ)
    (τ₂ : SeriesAlgHom k K σ') {I : Set K}, PreservesCoeffs τ₁ R → PreservesCoeffs τ₂ R → SeriesCommute R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  intros
  apply coeffSpan_comm_subset <;> assumption

theorem coeffSpan_coeffSpan_subset_of_isGroupLaw_anyField : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K}, PreservesCoeffs p.τ R → p.T ∈ R → p.IsGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I := by
  intros
  apply coeffSpan_coeffSpan_subset_of_isGroupLaw <;> assumption

theorem coeffSpan_composeList_absorbs : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → l.Pairwise (Commutes R) → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (composeList l).τ I) ⊆ coeffSpan R (composeList l).τ I ∧ coeffSpan R (composeList l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (composeList l).τ I := by
  intro K _ _ R l I hh hpw p hp
  exact ⟨coeffSpan_coeffSpan_composeList_subset_of_mem l hh hpw p hp I, coeffSpan_composeList_coeffSpan_subset_of_mem l hh hpw p hp I⟩

theorem coeffSpan_composeList_mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l l' : List (LocalPresentation k K)),
    List.Forall₂ (fun p p' : LocalPresentation k K => PreservesCoeffs p.τ R ∧ PreservesCoeffs p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (composeList l').τ I ⊆ coeffSpan R (composeList l).τ I :=
  fun l l' h => coeffSpan_composeList_mono_of_forall₂ l l' h

end Desingularization.SemistableReduction.BallFamilies.CoeffSpan
