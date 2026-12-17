import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preserves_and_radius_mem : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation k K} {A : Subalgebra k K}, p.IsAdaptedToChart A →
    Preserves p.τ A ∧ p.T ∈ A := by
  intro K _ _ p A h
  exact preserves_and_radius_mem_of_isAdaptedToChart h

theorem preserves_localization (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K},
    IsConstantCoeffSection τ → Preserves τ A → IsLocalizationOf A R → Preserves τ R := by
  intro K _ _ σ τ A R hτ hk hl
  exact preserves_of_isLocalizationOf hA τ hτ hk hl

theorem forall_mem_spanIn_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K},
    Preserves τ R → (∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) → ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro K _ _ σ τ R S T hR hS
  exact hasCoeffsIn_spanIn_of_mem_spanIn τ hR hS

theorem forall_mem_adjoin_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {B : Subalgebra k K} {S : Set K},
    (∀ c : k, HasCoeffsIn B (τ (algebraMap k K c))) →
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f) := by
  intro K _ _ σ τ B S hk h
  exact hasCoeffsIn_of_mem_adjoin τ hk h

theorem preserves_radicalIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K},
    Preserves τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (radicalIn R I) (τ f)) → Preserves τ (radicalIn R I) := by
  intro K _ _ σ τ R I hR hI h
  exact preserves_radicalIn_of_hasCoeffsIn τ hR hI h

theorem isUnitMultiple_of_mem_of_isNormal (hIc : BirationalSubalgebras.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K}
    {g : K}, IsConstantCoeffSection τ → IsNormal R → g ∈ R → g ≠ 0 → HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R {g})) (τ g) → IsUnitMultiple R τ g := by
  intro K _ _ σ τ R g hτ hR _ hg0 h
  exact isUnitMultiple_of_isNormal hIc τ hτ hR hg0 h

theorem isUnitMultiple_of_radicalIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : BirationalSubalgebras.KrullProperty k) (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type}
    (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {πR : Set K} {m : K}, IsConstantCoeffSection τ → IsPoint R →
    Preserves τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, HasCoeffsIn (radicalIn R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ radicalIn R {m} → IsUnitMultiple R τ m := by
  intro K _ _ σ τ R πR m hτ hR hk hπ hne hrad hm hm0 hπm
  refine ⟨C m⁻¹ * τ m, fun d => ?_, by rw [map_mul, constantCoeff_C, hτ m, inv_mul_cancel₀ hm0],
    by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul]⟩
  change _ ∈ R
  rw [hK.mem hR]
  intro ξ hξ hdvr
  exact hasCoeffsIn_C_inv_mul_of_dvr hB hA τ hτ hk hξ hπ hne hrad hm hm0 hπm d

theorem exists_isGenericTranslate_of_isConstantCoeffSection (hB : BirationalSubalgebras.SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {z : Subalgebra k K},
    IsConstantCoeffSection τ → IsPoint z → Preserves τ z → ∃ ξ, IsGenericTranslate τ z ξ := by
  intro K _ _ σ τ z _ hz hk
  exact exists_isGenericTranslate hB τ hz hk

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
