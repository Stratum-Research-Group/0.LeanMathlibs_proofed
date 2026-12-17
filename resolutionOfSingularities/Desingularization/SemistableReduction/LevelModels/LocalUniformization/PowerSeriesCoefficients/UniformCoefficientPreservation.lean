import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitsInRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem mapsCoeffsInto_and_radius_mem_uniform : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation vk K} {A : Subalgebra vk.integer K}, p.IsAlgebraicOn A →
    MapsCoeffsInto p.τ A ∧ p.T ∈ A := by
  intro K _ _ p A h
  exact mapsCoeffsInto_and_radius_mem_of_isAlgebraicOn h

theorem mapsCoeffsInto_of_isLocalizationOf_uniform (hA : CoeffSpanProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {A R : Subalgebra vk.integer K},
    IsDeformationMap τ → MapsCoeffsInto τ A → IsLocalizationOf A R → MapsCoeffsInto τ R := by
  intro K _ _ σ τ A R hτ hk hl
  exact mapsCoeffsInto_of_isLocalizationOf hA τ hτ hk hl

theorem hasCoeffsIn_span_of_mem_span_uniform : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {S T : Set K},
    MapsCoeffsInto τ R → (∀ f ∈ S, HasCoeffsIn (span R T) (τ f)) → ∀ f ∈ span R S, HasCoeffsIn (span R T) (τ f) := by
  intro K _ _ σ τ R S T hR hS
  exact hasCoeffsIn_span_of_mem_span τ hR hS

theorem hasCoeffsIn_of_mem_adjoin_uniform : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {B : Subalgebra vk.integer K} {S : Set K},
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin vk.integer S, HasCoeffsIn B (τ f) := by
  intro K _ _ σ τ B S h
  exact hasCoeffsIn_of_mem_adjoin τ h

theorem mapsCoeffsInto_radical_uniform : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {I : Set K},
    MapsCoeffsInto τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (radical R I) (τ f)) → MapsCoeffsInto τ (radical R I) := by
  intro K _ _ σ τ R I hR hI h
  exact mapsCoeffsInto_radical τ hR hI h

theorem scalesByUnit_of_hasCoeffsIn_integralClosure_uniform (hIc : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K}
    {g : K}, IsDeformationMap τ → IsNormal R → g ∈ R → g ≠ 0 → HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (span R {g})) (τ g) → ScalesByUnit R τ g := by
  intro K _ _ σ τ R g hτ hR _ hg0 h
  exact scalesByUnit_of_hasCoeffsIn_integralClosureIdeal hIc τ hτ hR hg0 h

theorem scalesByUnit_of_scalesByUnit_mul (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CommutativeAlgebra.KrullDomainProperty vk) (hA : CoeffSpanProperties vk) (hV : CommutativeAlgebra.ValuativeTest vk) (hL : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk) (hMS : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {m m' : K}, IsDeformationMap τ →
    MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint R → MapsCoeffsInto τ R → m ∈ R → m' ∈ R → m * m' ≠ 0 → ScalesByUnit R τ (m * m') → ScalesByUnit R τ m := by
  intro K _ _ σ _ τ R m m' hτ hlev hR hk hm hm' h0 hs
  have hm0 : m ≠ 0 := left_ne_zero_of_mul h0
  refine ⟨C m⁻¹ * τ m, fun d => ?_, by rw [map_mul, constantCoeff_C, hτ m, inv_mul_cancel₀ hm0],
    by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul]⟩
  change _ ∈ R
  rw [hK.mem hR]
  intro ξ hξ hr
  exact hasCoeffsIn_C_inv_mul_of_isRankOneValuation hB hV hL hMS τ hτ hlev hR hk hξ hr hm hm' h0 hs d

theorem exists_isGenericTranslate (hB : CommutativeAlgebra.SpecLocalizationProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom vk K σ) {z : Subalgebra vk.integer K},
    IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsPoint z → MapsCoeffsInto τ z → ∃ ξ, IsGenericTranslate τ z ξ := by
  intro K _ _ σ τ z _ _ hz hk
  exact exists_isGenericTranslate_of_mapsCoeffsInto hB τ hz hk

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffLifting
