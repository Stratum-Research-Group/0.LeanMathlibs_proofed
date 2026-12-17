import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def wallQuotientIdeal (A : LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  mulIdeal (addIdeal a b) (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b))

def wallQuotientOpen (A : LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.Model k A.K :=
  {R | R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b) ∧ Desingularization.LogRegularModels.pullback A.space a R ⊆ Desingularization.LogRegularModels.pullback A.space b R ∧
    mulIdeal (powIdeal A.uniformizerIdeal (N * M)) (Desingularization.LogRegularModels.pullback A.space b) R ⊆ Desingularization.LogRegularModels.pullback A.space a R}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def WallQuotientLiesOverOpen : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  A.IsStable (wallQuotientIdeal A N M a b) ∧ Desingularization.LogRegularModels.IsOpenSubspace (wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b)) ∧
  ∀ R' ∈ wall A B i μ M a b Ξ, ∃ R₀ ∈ wallQuotientOpen A N M a b, Desingularization.LogRegularModels.Dominates (R'.comap i) R₀

def WallPointIsTorsorLocalization : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, ∀ f g : A.K,
  pullAlong i A.space a R' = Desingularization.LogRegularModels.spanIn R' {i f} → pullAlong i A.space b R' = Desingularization.LogRegularModels.spanIn R' {i g} → Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i g / i f) →
  R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R'.comap i : Set A.K) ∪
    {μ ^ M * i g / i f, (μ ^ M * i g / i f)⁻¹})))

def ExistsDescendedModelOfWall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∃ r₀ : Desingularization.LogRegularModels.IdealSheaf k A.K, IsStrictlyStable A.c (wallQuotientOpen A N M a b) r₀ ∧ Desingularization.LogRegularModels.IsCosupportedIn (wallQuotientOpen A N M a b) r₀ A.uniformizerIdeal ∧
    ∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space (wallQuotientIdeal A N M a b)) (Desingularization.LogRegularModels.extendByClosure (wallQuotientOpen A N M a b) r₀)

def WallIsBlowupOfPullback : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ r : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable r →
  (∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup A.space r) →
  ∀ R' ∈ wall A B i μ M a b Ξ, R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b))
end Desingularization.SemistableReduction.BallFamilies
