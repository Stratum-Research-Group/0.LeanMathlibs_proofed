import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.BlowupChartCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservationIntegralClosure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem forall_hasCoeffsIn_of_mul_pow : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {N : Subalgebra k K}
    {D F : MvPowerSeries σ K}, IsNoetherianRing N →
    IsNormal N → D ≠ 0 → (∀ n : ℕ, HasCoeffsIn N (D * F ^ n)) → HasCoeffsIn N F :=
  fun hN hn hD h => hasCoeffsIn_of_mul_pow_of_isNormal hN hn hD h

theorem forall_preservesCoeffs_normalize (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : BirationalAlgebra.NormalizationFinite k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : SeriesAlgHom k K σ) {A : Subalgebra k K}, IsDeformation τ → A.FG → SpansFractionField A →
    (∀ f ∈ A, HasCoeffsIn (Desingularization.LogRegularModels.normalization A) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.normalization A) :=
  fun τ _ hτ hA hF h => preservesCoeffs_normalize hB hN τ hτ hA hF h

theorem forall_preservesCoeffs_integralClosure (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hIc : BirationalAlgebra.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K}, IsNoetherianRing R →
    IsNormal R → PreservesCoeffs τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R I) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.integralClosureIdeal R I) :=
  fun τ _ _ hR hn hk hI h => preservesCoeffs_integralClosure hB hIc τ hR hn hk hI h

theorem forall_preservesCoeffs_normalizedBlowupChart (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hN : BirationalAlgebra.NormalizationFinite k) (hIc : BirationalAlgebra.IntegralClosureProperties k) (hA : CoeffSpanProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ) {A : Subalgebra k K}
    {S : Set K} {s : K}, IsDeformation τ →
    Desingularization.LogRegularModels.IsAffineChart A → PreservesCoeffs τ A → S.Finite → S ⊆ A → s ∈ S → s ≠ 0 →
    (∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R S)) (τ f)) → PreservesCoeffs τ (normalizedBlowupChart A S s) ∧ MapsToUnitMultiple (normalizedBlowupChart A S s) τ s :=
  fun τ _ _ _ hτ hch hk hS hSA hs hs0 hic => preservesCoeffs_normalizedBlowupChart hB hN hIc hA τ hτ hch hk hS hSA hs hs0 hic

end Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
