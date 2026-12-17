import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.IsUnitInRadical
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LiftSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem forall_preservesCoeffs_and_radius_mem : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation k K} {A : Subalgebra k K}, p.IsAlgebraicOn A →
    PreservesCoeffs p.τ A ∧ p.T ∈ A := by
  intro K _ _ p A h
  exact preservesCoeffs_and_radius_mem_of_isAlgebraicOn h

theorem forall_preservesCoeffs_of_isLocalizationOf (hA : CoeffSpanProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {A R : Subalgebra k K},
    IsDeformation τ → PreservesCoeffs τ A → IsLocalizationOf A R → PreservesCoeffs τ R := by
  intro K _ _ σ τ A R hτ hk hl
  exact preservesCoeffs_of_isLocalizationOf hA τ hτ hk hl

theorem forall_hasCoeffsIn_spanIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {S T : Set K},
    PreservesCoeffs τ R → (∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f)) → ∀ f ∈ Desingularization.LogRegularModels.spanIn R S, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R T) (τ f) := by
  intro K _ _ σ τ R S T hR hS
  exact hasCoeffsIn_spanIn τ hR hS

theorem forall_hasCoeffsIn_adjoin : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {B : Subalgebra k K} {S : Set K},
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f) := by
  intro K _ _ σ τ B S h
  exact hasCoeffsIn_adjoin τ h

theorem forall_preservesCoeffs_rad : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {I : Set K},
    PreservesCoeffs τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (Desingularization.LogRegularModels.radical R I) (τ f)) → PreservesCoeffs τ (Desingularization.LogRegularModels.radical R I) := by
  intro K _ _ σ τ R I hR hI h
  exact preservesCoeffs_rad τ hR hI h

theorem forall_mapsToUnitMultiple_of_hasCoeffsIn_integralClosure (hIc : BirationalAlgebra.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {R : Subalgebra k K}
    {g : K}, IsDeformation τ → IsNormal R → g ∈ R → g ≠ 0 → HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R {g})) (τ g) → MapsToUnitMultiple R τ g := by
  intro K _ _ σ τ R g hτ hR _ hg0 h
  exact mapsToUnitMultiple_of_hasCoeffsIn_integralClosure hIc τ hτ hR hg0 h

theorem mapsToUnitMultiple_of_subset_rad_singleton (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : BirationalAlgebra.KrullProperty k) (hA : CoeffSpanProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type}
    (τ : SeriesAlgHom k K σ) {R : Subalgebra k K} {πR : Set K} {m : K}, IsDeformation τ → IsPoint R →
    PreservesCoeffs τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, HasCoeffsIn (Desingularization.LogRegularModels.radical R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ Desingularization.LogRegularModels.radical R {m} → MapsToUnitMultiple R τ m := by
  intro K _ _ σ τ R πR m hτ hR hk hπ hne hrad hm hm0 hπm
  refine ⟨C m⁻¹ * τ m, fun d => ?_, by rw [map_mul, constantCoeff_C, hτ m, inv_mul_cancel₀ hm0],
    by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul]⟩
  change _ ∈ R
  rw [hK.mem hR]
  intro ξ hξ hdvr
  exact hasCoeffsIn_C_inv_mul_of_dvr hB hA τ hτ hk hξ hπ hne hrad hm hm0 hπm d

theorem forall_exists_isGenericTranslate (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : SeriesAlgHom k K σ) {z : Subalgebra k K},
    IsDeformation τ → IsPoint z → PreservesCoeffs τ z → ∃ ξ, IsGenericTranslate τ z ξ := by
  intro K _ _ σ τ z _ hz hk
  exact exists_isGenericTranslate hB τ hz hk

end Desingularization.SemistableReduction.BallFamilies.LiftSeries
