import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordAbsorbsLetters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem subset_coeffSpan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsConstantCoeffSection τ →
    I ⊆ coeffSpan R τ I :=
  fun h => subset_coeffSpan_of_isConstantCoeffSection h

theorem coeffSpan_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun h => coeffSpan_subset_coeffSpan h

theorem coeffSpan_spanIn_and_spanIn_coeffSpan_of_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra k K} (τ : PowerSeriesHom k K σ) {S : Set K}, Preserves τ R' → R ≤ R' →
    coeffSpan R' τ (spanIn R' S) = coeffSpan R' τ S ∧ spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S :=
  by intros; apply coeffSpan_spanIn_eq_of_le_of_preserves <;> assumption

theorem coeffSpan_compExpansion : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, Preserves τ₁ R → coeffSpan R (compExpansion τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_compExpansion_eq_coeffSpan_coeffSpan <;> assumption

theorem coeffSpan_subst_subset : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasZeroConstantCoeffIn R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I :=
  fun hc h => coeffSpan_subset_of_eq_subst hc h

theorem coeffSpan_swap_subset_of_seriesCommute : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ)
    (τ₂ : PowerSeriesHom k K σ') {I : Set K}, Preserves τ₁ R → Preserves τ₂ R → SeriesCommute R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_coeffSpan_subset_swap <;> assumption

theorem coeffSpan_idem_subset_of_isGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (p : LocalPresentation k K) {I : Set K}, Preserves p.τ R → p.T ∈ R → p.IsGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I :=
  by intros; apply coeffSpan_coeffSpan_subset_of_isGroupLaw <;> assumption

theorem coeffSpan_wordExpansion_absorbs_letter : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l : List (LocalPresentation k K)) {I : Set K},
    (∀ p ∈ l, Preserves p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw) → ∀ {b : ℕ}, IsAdmissibleWord R b l → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (wordExpansion l).τ I) ⊆ coeffSpan R (wordExpansion l).τ I ∧ coeffSpan R (wordExpansion l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (wordExpansion l).τ I :=
  wordExpansion_absorbs_letters_of_isAdmissibleWord

theorem coeffSpan_wordExpansion_mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} (l l' : List (LocalPresentation k K)),
    List.Forall₂ (fun p p' : LocalPresentation k K => Preserves p.τ R ∧ Preserves p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (wordExpansion l').τ I ⊆ coeffSpan R (wordExpansion l).τ I :=
  fun l l' h => coeffSpan_wordExpansion_subset_of_pointwise l l' h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
