import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormMultiplicative
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem forall_isBoundedMulSeminorm_of_hasCenter : ∀ {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint vk K} {R : Subalgebra vk.integer K}, w.HasCenter R → IsBoundedMulSeminorm R w.v :=
  fun hw => isBoundedMulSeminorm_toFun_of_hasCenter hw

theorem forall_le_of_mem_span_and_integralClosureIdeal : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ} {S : Set K} {t : ℝ}, IsBoundedMulSeminorm R ν → S ⊆ R → 0 ≤ t →
    (∀ s ∈ S, ν s ≤ t) → (∀ f ∈ span R S, ν f ≤ t) ∧ ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R S, f ∈ R → ν f ≤ t :=
  fun h hS ht hb => le_of_mem_span_and_integralClosureIdeal h hS ht hb

theorem forall_coeff_le_gaussNorm_and_le_one_and_nonneg : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {F : MvPowerSeries σ K}, IsBoundedMulSeminorm R ν →
    HasCoeffsIn R F → (∀ d, ν (coeff d F) ≤ gaussNorm ν F) ∧ gaussNorm ν F ≤ 1 ∧ 0 ≤ gaussNorm ν F :=
  fun h hF => coeff_le_gaussNorm_and_le_one_and_nonneg h hF

theorem exists_gaussNorm_eq_of_isPoint_or_isAffineChart (hB : SpecLocalizationProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {F : MvPowerSeries σ K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → HasCoeffsInFieldOfDefinition vk F → IsBoundedMulSeminorm R ν → HasCoeffsIn R F → ∃ d, gaussNorm ν F = ν (coeff d F) :=
  fun hN hFl h hF => exists_gaussNorm_eq_of_coeffIdealFG hB (hL hN hFl hF) h hF

theorem gaussNorm_mul_and_add_le_of_isPoint_or_isAffineChart (hB : SpecLocalizationProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra vk.integer K} {ν : K → ℝ} {F G : MvPowerSeries σ K},
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → HasCoeffsInFieldOfDefinition vk F → HasCoeffsInFieldOfDefinition vk G → IsBoundedMulSeminorm R ν → HasCoeffsIn R F → HasCoeffsIn R G →
    gaussNorm ν (F * G) = gaussNorm ν F * gaussNorm ν G ∧ gaussNorm ν (F + G) ≤ max (gaussNorm ν F) (gaussNorm ν G) :=
  fun hN hFl hGl h hF hG => gaussNorm_mul_and_add_le_of_coeffIdealFG hB (hL hN hFl hF) (hL hN hGl hG) h hF hG

theorem isBoundedMulSeminorm_gaussNorm_comp_of_isPoint_or_chart (hB : SpecLocalizationProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) (hM : MoveOfLevelMapsToFiniteLevel vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ : PowerSeriesHom vk K σ),
    (IsPoint R ∨ GlobalPrincipalization.IsAffineChart R) → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsBoundedMulSeminorm R ν → MapsCoeffsInto τ R → IsBoundedMulSeminorm R fun f => gaussNorm ν (τ f) :=
  fun τ hN hτ h hk => isBoundedMulSeminorm_gaussNorm_comp_of_coeffIdealFG hB τ (fun x hx => hL hN (hM τ hτ x) (hk x hx)) h hk

theorem forall_gaussNorm_le_iff_forall_coeffSpan_le : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ : K → MvPowerSeries σ K) {I : Set K} {t : ℝ},
    IsBoundedMulSeminorm R ν → MapsCoeffsInto τ R → I ⊆ R → 0 ≤ t → ((∀ f ∈ I, gaussNorm ν (τ f) ≤ t) ↔ ∀ g ∈ coeffSpan R τ I, ν g ≤ t) :=
  by intro K _ _ σ R ν τ I t h hk hI ht; exact gaussNorm_comp_le_iff_coeffSpan_le τ h hk hI ht

theorem forall_gaussNorm_composeExpansions : ∀ {K : Type u} [Field K] [Algebra k K] {σ σ' : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} (τ₁ : K → MvPowerSeries σ K)
    (τ₂ : K → MvPowerSeries σ' K), IsBoundedMulSeminorm R ν → MapsCoeffsInto τ₁ R → MapsCoeffsInto τ₂ R → ∀ f ∈ R,
    gaussNorm ν (composeExpansions τ₁ τ₂ f) = gaussNorm (fun g => gaussNorm ν (τ₁ g)) (τ₂ f) :=
  fun τ₁ τ₂ h h1 h2 f hf => gaussNorm_composeExpansions τ₁ τ₂ h h1 h2 f hf

theorem forall_gaussNorm_eq_of_scalesByUnit : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {ν : K → ℝ} {τ : K → MvPowerSeries σ K} {m : K},
    IsBoundedMulSeminorm R ν → m ∈ R → ScalesByUnit R τ m → gaussNorm ν (τ m) = ν m :=
  fun h hm hs => gaussNorm_eq_of_scalesByUnit h hm hs

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
