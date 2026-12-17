import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WeightGradingWalls
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def quotientCenterIdeal (A : LocalizedFrame k) (N M : ℕ) (a b : IdealSheaf k A.K) : IdealSheaf k A.K :=
  mulIdeal (addIdeal a b) (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b))

def quotientOpen (A : LocalizedFrame k) (N M : ℕ) (a b : IdealSheaf k A.K) : BirationalSpace k A.K :=
  {R | R ∈ normalizedBlowup A.space (quotientCenterIdeal A N M a b) ∧ pullback A.space a R ⊆ pullback A.space b R ∧
    mulIdeal (powIdeal A.boundaryIdeal (N * M)) (pullback A.space b) R ⊆ pullback A.space a R}
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def QuotientOpenLiesOver : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  A.IsStable (quotientCenterIdeal A N M a b) ∧ IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) ∧
  ∀ R' ∈ wall A B i μ M a b Ξ, ∃ R₀ ∈ quotientOpen A N M a b, Dominates (R'.comap i) R₀

def WallPointIsTorsorLocalization : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, ∀ f g : A.K,
  pullbackIdeal i A.space a R' = spanIn R' {i f} → pullbackIdeal i A.space b R' = spanIn R' {i g} → IsUnitIn R' (μ ^ M * i g / i f) →
  R' ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k (i '' (R'.comap i : Set A.K) ∪
    {μ ^ M * i g / i f, (μ ^ M * i g / i f)⁻¹})))

def QuotientModelDescends : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∃ r₀ : IdealSheaf k A.K, IsStrictlyStable A.c (quotientOpen A N M a b) r₀ ∧ IsCosupportedIn (quotientOpen A N M a b) r₀ A.boundaryIdeal ∧
    ∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ normalizedBlowup (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) (extendFromOpen (quotientOpen A N M a b) r₀)

def WallIsBlowupOfPullback : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ r : IdealSheaf k A.K, A.IsStable r →
  (∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ normalizedBlowup A.space r) →
  ∀ R' ∈ wall A B i μ M a b Ξ, R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
