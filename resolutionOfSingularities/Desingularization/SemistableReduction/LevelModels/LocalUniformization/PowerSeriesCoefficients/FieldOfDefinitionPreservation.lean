import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ExtensionMapsFieldOfDefinitionToPowerSeries : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} [Finite ι]
    (i : K →ₐ[k] K') (v : ι → K') (ψ : K →ₐ[k] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K') (τ : PowerSeriesHom vk K' σ),
    AlgebraicIndependent i.fieldRange v → IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
    (∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧
      (∀ f ∈ K₀, ∀ d, coeff d (ψ f) ∈ Subfield.closure (i '' (K₀ : Set K) ∪ Set.range v)) ∧
      ∀ a d, coeff d (w a) ∈ Subfield.closure (i '' (K₀ : Set K) ∪ Set.range v)) →
    (∀ f, τ (i f) = ψ f) → (∀ a, τ (v a) = w a) → MapsFieldOfDefinitionToPowerSeries vk ⇑τ

def TranslationMapsFieldOfDefinitionToPowerSeries : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk K σ), IsDeformationMap τ₀ → IsTranslationBy τ₀ x ε X 1 → IsSeparablyGenerated vk x → Algebra.EssFiniteType k K → MapsFieldOfDefinitionToPowerSeries vk ⇑τ₀

def ResidueMapPreservesLargeFieldOfDefinition : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K)
    (ρ : ξ →ₐ[vk.integer] K'), SemistableBlowups.IsResidueMap ξ ρ → IsPoint ξ → ∀ K₀ : Subfield K, IsFieldOfDefinition vk K₀ →
    ∃ K₁ : Subfield K, IsFieldOfDefinition vk K₁ ∧ K₀ ≤ K₁ ∧ (∃ C : Set k, K₁ = Subfield.closure ((K₀ : Set K) ∪ algebraMap k K '' C)) ∧
      IsFieldOfDefinition vk (Subfield.closure (ρ '' {x : ξ | (x : K) ∈ K₁}))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
