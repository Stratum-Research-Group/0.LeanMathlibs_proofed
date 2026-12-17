import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupChartCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralClosureIdealCoefficientMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem forall_hasCoeffsIn_of_hasCoeffsIn_mul_pow (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hNF : CommutativeAlgebra.NormalizationFinite vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra vk.integer K}
    {D F : MvPowerSeries σ K},
    (∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F :=
  fun hN hn hD h => hasCoeffsIn_of_hasCoeffsIn_mul_pow hB hKr hNF hN hn hD h

theorem forall_mapsCoeffsInto_normalization (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hN : CommutativeAlgebra.NormalizationFinite vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}, IsDeformationMap τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A) (τ f)) → MapsCoeffsInto τ (GlobalPrincipalization.normalization A) :=
  fun τ _ hτ hA hF h => mapsCoeffsInto_normalization hB hKr hN τ hτ hA hF h

theorem forall_mapsCoeffsInto_integralClosureIdeal (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hIc : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ →
    IsNormal R → MapsCoeffsInto τ R → I ⊆ R → (∃ S : Set K, S.Finite ∧ span R S = span R I) →
    (∀ f ∈ I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) (τ f)) → MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) :=
  fun τ _ _ hR hτ hn hk hI hfg h => mapsCoeffsInto_integralClosureIdeal hB hIc hL hMS τ hR hτ hn hk hI hfg h

theorem forall_mapsCoeffsInto_normalizedBlowupChart (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hN : CommutativeAlgebra.NormalizationFinite vk) (hIc : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hA : CoeffSpanProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}
    {S : Set K} {s : K}, IsDeformationMap τ →
    GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R S)) (τ f)) → MapsCoeffsInto τ (normalizedBlowupChart A S s) ∧ ScalesByUnit (normalizedBlowupChart A S s) τ s :=
  fun τ _ _ _ hτ hch hk hS hSA hs hs0 hic => mapsCoeffsInto_and_scalesByUnit_normalizedBlowupChart hB hKr hN hIc hA τ hτ hch hk hS hSA hs hs0 hic

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
