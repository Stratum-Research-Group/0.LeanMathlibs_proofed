import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpanExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem subset_coeffSpan : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I : Set K}, IsDeformationMap τ →
    I ⊆ coeffSpan R τ I :=
  fun h => subset_coeffSpan_of_isDeformationMap h

theorem coeffSpan_mono : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I J : Set K}, I ⊆ J →
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun h => coeffSpan_subset_coeffSpan h

theorem coeffSpan_span_eq_and_span_coeffSpan_eq : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R R' : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {S : Set K}, MapsCoeffsInto τ R' → R ≤ R' →
    coeffSpan R' τ (span R' S) = coeffSpan R' τ S ∧ span R' (coeffSpan R τ S) = coeffSpan R' τ S :=
  by intros; apply coeffSpan_span_of_le <;> assumption

theorem coeffSpan_composeExpansions : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K}, MapsCoeffsInto τ₁ R → coeffSpan R (composeExpansions τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_composeExpansions_eq <;> assumption

theorem coeffSpan_subset_of_eq_subst : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K}, HasCoeffsInWithoutConstant R c →
    (∀ f, τ' f = subst c (τ f)) → coeffSpan R τ' I ⊆ coeffSpan R τ I :=
  fun hc h => coeffSpan_subst_subset hc h

theorem coeffSpan_coeffSpan_comm : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} [Finite σ] [Finite σ'] {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ)
    (τ₂ : PowerSeriesHom vk K σ') {I : Set K}, MapsCoeffsInto τ₁ R → MapsCoeffsInto τ₂ R → CommutesUpToSubstitution R τ₁ τ₂ →
    coeffSpan R τ₂ (coeffSpan R τ₁ I) ⊆ coeffSpan R τ₁ (coeffSpan R τ₂ I) :=
  by intros; apply coeffSpan_comm_of_commutesUpToSubstitution <;> assumption

theorem coeffSpan_idempotent_of_hasGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (p : LocalPresentation vk K) {I : Set K}, MapsCoeffsInto p.τ R → p.T ∈ R → p.HasGroupLaw →
    coeffSpan R p.τ (coeffSpan R p.τ I) ⊆ coeffSpan R p.τ I :=
  by intros; apply coeffSpan_coeffSpan_subset_of_hasGroupLaw <;> assumption

theorem coeffSpan_expansionOfList_absorbs_of_hasGroupLaw : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (l : List (LocalPresentation vk K)) {I : Set K},
    (∀ p ∈ l, MapsCoeffsInto p.τ R ∧ p.T ∈ R ∧ p.HasGroupLaw) → l.Pairwise (CommuteUpToSubstitution R) → ∀ p ∈ l,
    coeffSpan R p.τ (coeffSpan R (expansionOfList l).τ I) ⊆ coeffSpan R (expansionOfList l).τ I ∧ coeffSpan R (expansionOfList l).τ (coeffSpan R p.τ I) ⊆ coeffSpan R (expansionOfList l).τ I :=
  by
    intro K _ _ R l I hh hpw p hp
    exact ⟨coeffSpan_coeffSpan_expansionOfList_subset l hh hpw p hp I, coeffSpan_expansionOfList_coeffSpan_subset l hh hpw p hp I⟩

theorem coeffSpan_expansionOfList_mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} (l l' : List (LocalPresentation vk K)),
    List.Forall₂ (fun p p' : LocalPresentation vk K => MapsCoeffsInto p.τ R ∧ MapsCoeffsInto p'.τ R ∧ ∀ I, coeffSpan R p'.τ I ⊆ coeffSpan R p.τ I) l l' →
    ∀ I, coeffSpan R (expansionOfList l').τ I ⊆ coeffSpan R (expansionOfList l).τ I :=
  fun l l' h => coeffSpan_expansionOfList_subset_of_forall₂ l l' h

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
