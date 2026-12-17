import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientPreservationCharts
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.IntegralClosureIdealCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.CoeffsMulPow
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationCoeffs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizedBlowupChartCoeffs
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeriesSubring
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem hasCoeffsIn_of_forall_hasCoeffsIn_mul_pow {K : Type u} [Field K] [Algebra k K] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hNF : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) :
    ∀ {σ : Type} [Finite σ] {N : Subalgebra vk.integer K}
    {D F : MvPowerSeries σ K},
    (∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F :=
  fun hN hn hD h => hasCoeffsIn_coe_of_forall_mul_pow hB hKr hNF hN hn hD h

theorem mapsCoeffsInto_normalization {K : Type u} [Field K] [Algebra k K] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) : ∀ {σ : Type} [Finite σ]
    (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}, IsDeformationMap τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A) (τ f)) → MapsCoeffsInto τ (GlobalPrincipalization.normalization A) :=
  fun τ _ hτ hA hF h => mapsCoeffsInto_normalization_of_fg hB hKr hN τ hτ hA hF h

theorem mapsCoeffsInto_integralClosureIdeal {K : Type u} [Field K] [Algebra k K] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) :
    ∀ {σ : Type} [Finite σ]
    (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ →
    IsNormal R → MapsCoeffsInto τ R → I ⊆ R → (∃ S : Set K, S.Finite ∧ span R S = span R I) →
    (∀ f ∈ I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) (τ f)) → MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) :=
  fun τ _ _ hR hτ hn hk hI hfg h => mapsCoeffsInto_integralClosureIdeal_of_isPoint_or_isAffineChart hB hIc hL hMS τ hR hτ hn hk hI hfg h

theorem mapsCoeffsInto_normalizedBlowupChart_and_scalesByUnit {K : Type u} [Field K] [Algebra k K] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hKr : CommutativeAlgebra.KrullDomainProperty vk) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizationFinite vk K) (hIc : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureProperties vk K) (hA : CoeffSpanProperties vk) :
    ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}
    {S : Set K} {s : K}, IsDeformationMap τ →
    GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R S)) (τ f)) → MapsCoeffsInto τ (normalizedBlowupChart A S s) ∧ ScalesByUnit (normalizedBlowupChart A S s) τ s :=
  fun τ _ _ _ hτ hch hk hS hSA hs hs0 hic => mapsCoeffsInto_and_scalesByUnit_normalizedBlowupChart hB hKr hN hIc hA τ hτ hch hk hS hSA hs hs0 hic

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion.CoefficientsOnCharts
