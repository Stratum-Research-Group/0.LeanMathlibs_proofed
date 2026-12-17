import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormGenericTranslate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem eq_on_of_mem_spec_of_eq_on : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra vk.integer K} {ν ν' : K → ℝ}, ξ ∈ spec R → IsBoundedMulSeminorm ξ ν → IsBoundedMulSeminorm ξ ν' →
    (∀ f ∈ R, ν f = ν' f) → ∀ f ∈ ξ, ν f = ν' f :=
  forall_eq_of_mem_spec_of_eq (k := k)

theorem exists_seminormPoint_eq_on_spec : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {ν : K → ℝ}, IsBoundedMulSeminorm R ν →
    ((∀ c : k, algebraMap k K c ∈ R → ν (algebraMap k K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k K c ∈ R → ν (algebraMap k K c) = 1) → ∃ η : SeminormPoint vk K, η.R ∈ spec R ∧
    (∀ f ∈ R, η.v f = ν f) ∧ ∃ ξ ∈ spec R, η.HasCenter ξ ∧ ∀ f ∈ R, IsUnitIn ξ f ↔ ν f = 1 :=
  exists_seminormPoint_extending_with_center (k := k)

theorem seminormPoint_eq_of_mem_spec : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {η η' : SeminormPoint vk K}, η.R ∈ spec R → η'.R ∈ spec R →
    (∀ f ∈ R, η.v f = η'.v f) → η = η' :=
  seminormPoint_ext_of_mem_spec (k := k)

theorem isGenericTranslate_of_eq_gaussNorm (hB : SpecLocalizationProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) (hM : MoveOfLevelMapsToFiniteLevel vk) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} (τ : PowerSeriesHom vk K σ),
    IsPoint z → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ z → w.HasCenter z → η.HasCenter ξ → ξ ∈ spec z → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ f)) → IsGenericTranslate τ z ξ :=
  isGenericTranslate_of_toFun_eq_gaussNorm hB hL hM
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints
