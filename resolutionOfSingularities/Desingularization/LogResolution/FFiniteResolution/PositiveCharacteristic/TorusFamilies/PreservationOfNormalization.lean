import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NormalizedBlowupChartPreservation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegralClosureIdealPreservation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasCoeffsIn_of_mul_pow_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra k K}
    {D F : MvPowerSeries σ K}, IsNoetherianRing N →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F :=
  fun hN hn hD h => hasCoeffsIn_of_isNormal_of_mul_pow hN hn hD h

theorem preserves_normalization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hN : BirationalSubalgebras.NormalizationFinite k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}, IsConstantCoeffSection τ → A.FG → IsFractionSubalgebra A →
    (∀ f ∈ A, HasCoeffsIn (GlobalPresentations.normalization A) (τ f)) → Preserves τ (GlobalPresentations.normalization A) :=
  fun τ _ hτ hA hF h => preserves_normalization_of_hasCoeffsIn hB hN τ hτ hA hF h

theorem preserves_integralClosureIdeal (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K}, IsNoetherianRing R →
    IsNormal R → Preserves τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) (τ f)) → Preserves τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :=
  fun τ _ _ hR hn hk hI h => preserves_integralClosureIdeal_of_hasCoeffsIn hB hIc τ hR hn hk hI h

theorem preserves_normalizedBlowupChart (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hN : BirationalSubalgebras.NormalizationFinite k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) (hA : PowerSeriesMapProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) {A : Subalgebra k K}
    {S : Set K} {s : K}, IsConstantCoeffSection τ →
    GlobalPresentations.IsAffineChart A → Preserves τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R S)) (τ f)) → Preserves τ (normalizedBlowupChart A S s) ∧ IsUnitMultiple (normalizedBlowupChart A S s) τ s :=
  fun τ _ _ _ hτ hch hk hS hSA hs hs0 hic => preserves_normalizedBlowupChart_and_isUnitMultiple hB hN hIc hA τ hτ hch hk hS hSA hs hs0 hic

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizationPreservation
