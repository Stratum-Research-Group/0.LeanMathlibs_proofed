import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def ExistsCommonCenterOfGaussExtensions : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type} [Finite σ] {s : ℕ}
  (η η₁ : SeminormPoint vk K) (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) (i : K →ₐ[k] K') (v : Fin s → K') (c : Fin s → ℝ) (η' η₁' : SeminormPoint vk K'),
  η.R = ⊤ → η₁.R = ⊤ → IsPoint R → η.HasCenter R → η₁.HasCenter R → IsDeformationMap τ → MapsCoeffsInto τ R → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → (∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ f)) →
  IsPurelyTranscendentalBy i v → (∀ a, 0 < c a ∧ c a < 1) → IsGaussExtension i v c η η' → IsGaussExtension i v c η₁ η₁' →
  ∃ (R' : Subalgebra vk.integer K') (τ' : PowerSeriesHom vk K' σ), IsPoint R' ∧ η'.HasCenter R' ∧ η₁'.HasCenter R' ∧
    R' ∈ spec (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ Set.range v)) ∧ Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ IsDeformationMap τ' ∧ IsExtensionFixing i v τ τ' ∧
    MapsCoeffsInto τ' R' ∧ (∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (τ' f)) ∧ MapsFieldOfDefinitionToPowerSeries vk ⇑τ'
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
