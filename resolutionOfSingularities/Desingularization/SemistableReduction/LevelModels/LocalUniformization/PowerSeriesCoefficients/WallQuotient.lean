import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallDescentConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def wallQuotientIdeal (A : LocalizedFrame vk) (N M : ℕ) (a b : IdealSheaf vk A.K) : IdealSheaf vk A.K :=
  idealMul (idealAdd a b) (idealAdd a (idealMul (idealPow A.boundaryIdeal (N * M)) b))

def wallQuotientOpen (A : LocalizedFrame vk) (N M : ℕ) (a b : IdealSheaf vk A.K) : ModelSpace vk A.K :=
  {R | R ∈ normalizedBlowup A.variety (wallQuotientIdeal A N M a b) ∧ pullback A.variety a R ⊆ pullback A.variety b R ∧
    idealMul (idealPow A.boundaryIdeal (N * M)) (pullback A.variety b) R ⊆ pullback A.variety a R}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def QuotientOfWallLiesOverOpen : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  A.IsStableIdeal (wallQuotientIdeal A N M a b) ∧ IsOpenSubspace (wallQuotientOpen A N M a b) (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) ∧
  ∀ R' ∈ wall A B i μ M a b Ξ, ∃ R₀ ∈ wallQuotientOpen A N M a b, Dominates (R'.comap (i.restrictScalars vk.integer)) R₀

def WallPointIsTorsorLocalization : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, ∀ f g : A.K,
  pullbackIdeal i A.variety a R' = span R' {i f} → pullbackIdeal i A.variety b R' = span R' {i g} → IsUnitIn R' (μ ^ M * i g / i f) →
  R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set A.K) ∪
    {μ ^ M * i g / i f, (μ ^ M * i g / i f)⁻¹})))

def ExistsStableDescentIdeal : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ →
  ∃ r₀ : IdealSheaf vk A.K, IsStrictlyStable A.c (wallQuotientOpen A N M a b) r₀ ∧ IsCosupportedIn (wallQuotientOpen A N M a b) r₀ A.boundaryIdeal ∧
    ∀ R' ∈ wall A B i μ M a b Ξ, R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (wallQuotientOpen A N M a b) r₀)

def WallIsBlowupOfPullback : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∀ r : IdealSheaf vk A.K, A.IsStableIdeal r →
  (∀ R' ∈ wall A B i μ M a b Ξ, R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup A.variety r) →
  ∀ R' ∈ wall A B i μ M a b Ξ, R' ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety r) (levelIdeal i A.variety μ M a b))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
