import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

structure TaylorExpansionStable (K : Type u) [Field K] [Algebra k K] : Prop where
  kalg : ∀ {p : LocalPresentation vk K} {A : Subalgebra vk.integer K}, p.IsAlgebraicOn A → MapsCoeffsInto p.τ A ∧ p.T ∈ A
  kloc : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {A R : Subalgebra vk.integer K}, IsDeformationMap τ → MapsCoeffsInto τ A → IsLocalizationOf A R →
    MapsCoeffsInto τ R
  kspan : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {S T : Set K}, MapsCoeffsInto τ R →
    (∀ f ∈ S, HasCoeffsIn (span R T) (τ f)) → ∀ f ∈ span R S, HasCoeffsIn (span R T) (τ f)
  kadjoin : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {B : Subalgebra vk.integer K} {S : Set K},
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin vk.integer S, HasCoeffsIn B (τ f)
  krad : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K}, MapsCoeffsInto τ R → I ⊆ R →
    (∀ f ∈ I, HasCoeffsIn (radical R I) (τ f)) → MapsCoeffsInto τ (radical R I)
  cic : ∀ {σ : Type} [Finite σ] {N : Subalgebra vk.integer K} {D F : MvPowerSeries σ K},
    (∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ IsLocalizationOf A N) →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F
  mapsCoeffsInto_normalization : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K}, IsDeformationMap τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPrincipalization.normalization A) (τ f)) → MapsCoeffsInto τ (GlobalPrincipalization.normalization A)
  kicl : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ →
    IsNormal R → MapsCoeffsInto τ R → I ⊆ R → (∃ S : Set K, S.Finite ∧ span R S = span R I) →
    (∀ f ∈ I, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I) (τ f)) → MapsCoeffsInto τ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I)
  preserves_normalizedBlowupChart : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {A : Subalgebra vk.integer K} {S : Set K} {s : K}, IsDeformationMap τ →
    GlobalPrincipalization.IsAffineChart A → MapsCoeffsInto τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R S)) (τ f)) → MapsCoeffsInto τ (normalizedBlowupChart A S s) ∧ ScalesByUnit (normalizedBlowupChart A S s) τ s
  princ : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {g : K}, IsDeformationMap τ → IsNormal R → g ∈ R → g ≠ 0 →
    HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R {g})) (τ g) → ScalesByUnit R τ g
  kmono : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m m' : K}, IsDeformationMap τ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint R → MapsCoeffsInto τ R → m ∈ R → m' ∈ R → m * m' ≠ 0 → ScalesByUnit R τ (m * m') → ScalesByUnit R τ m
  ff : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {z ξ : Subalgebra vk.integer K} {I I' : Set K}, IsDeformationMap τ → IsPoint z →
    MapsCoeffsInto τ z → IsGenericTranslate τ z ξ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I' = span z S) → I ⊆ z → I' ⊆ z → span z I = I → span z I' = I' → MapsCoeffsInto τ I → MapsCoeffsInto τ I' →
    span ξ I' ⊆ span ξ I → I' ⊆ I
  exists_eq_span_singleton_of_isGenericTranslate : ∀ {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {z ξ : Subalgebra vk.integer K} {I : Set K} {g : K}, IsDeformationMap τ →
    IsPoint z → MapsCoeffsInto τ z → IsGenericTranslate τ z ξ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∃ S : Set K, S.Finite ∧ I = span z S) → I ⊆ z → span z I = I → MapsCoeffsInto τ I → span ξ I = span ξ {g} →
    ∃ g' ∈ I, I = span z {g'}
  exists_isGenericTranslate : ∀ {σ : Type} (τ : PowerSeriesHom vk K σ) {z : Subalgebra vk.integer K}, IsDeformationMap τ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint z → MapsCoeffsInto τ z →
    ∃ ξ, IsGenericTranslate τ z ξ

end Desingularization.SemistableReduction.FiniteNormalization.TaylorExpansion
