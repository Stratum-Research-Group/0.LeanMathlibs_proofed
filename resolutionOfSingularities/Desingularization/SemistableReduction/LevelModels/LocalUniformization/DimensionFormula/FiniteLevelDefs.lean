import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CoeffSpanFGOfFiniteLevel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} {R : Subalgebra vk.integer K} {F : MvPowerSeries σ K},
  (IsPoint R ∨ IsAffineChart R) → HasCoeffsInFieldOfDefinition vk F → HasCoeffsIn (R : Set K) F →
  ∃ T' : Set K, T'.Finite ∧ span R T' = span R (Set.range fun d => coeff d F)

def EtaleFlatnessRelationOfFiniteLevel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : K →ₐ[k] MvPowerSeries σ K)
    (A : Subalgebra vk.integer K) (B : Subalgebra vk.integer (MvPowerSeries σ K)) (t : MvPolynomial σ A →+* B),
  (∀ f, constantCoeff (τ f) = f) → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → IsAffineChart A → (∀ f ∈ (A : Set K), HasCoeffsIn (A : Set K) (τ f)) →
  (∀ b ∈ B, HasCoeffsIn (A : Set K) b) → (∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i) →
  (∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a) → t.Etale →
  ∀ b ∈ B, ∀ c ∈ B, ∀ x, b ≠ 0 → HasCoeffsIn (A : Set K) x → HasCoeffsInFieldOfDefinition vk x → b * x = c →
  ∃ (n : ℕ) (a : Fin n → B) (y : Fin n → MvPowerSeries σ K), (∀ l, HasCoeffsIn (A : Set K) (y l)) ∧
    (1 : MvPowerSeries σ K) = ∑ l, (a l : MvPowerSeries σ K) * y l ∧ ∀ l, x * (a l : MvPowerSeries σ K) ∈ B

def MoveOfLevelMapsToFiniteLevel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K), MapsFieldOfDefinitionToPowerSeries vk ⇑τ → ∀ f, HasCoeffsInFieldOfDefinition vk (τ f)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
