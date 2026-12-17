import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuGradingWall
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  mulIdeal (addIdeal a b) (addIdeal a (mulIdeal (powIdeal A.uniformizerIdeal (N * M)) b))

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.Model k A.K :=
  {R | R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) ∧ Desingularization.LogRegularModels.pullback A.space a R ⊆ Desingularization.LogRegularModels.pullback A.space b R ∧
    mulIdeal (powIdeal A.uniformizerIdeal (N * M)) (Desingularization.LogRegularModels.pullback A.space b) R ⊆ Desingularization.LogRegularModels.pullback A.space a R}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotientLiesOverOpen : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  A.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) ∧ Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) ∧
  ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, ∃ R₀ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b, Desingularization.LogRegularModels.Dominates (R'.comap i) R₀

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallPointIsTorsorLocalization : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, ∀ f g : A.K,
  pullAlong i A.space a R' = Desingularization.LogRegularModels.spanIn R' {i f} → pullAlong i A.space b R' = Desingularization.LogRegularModels.spanIn R' {i g} → Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i g / i f) →
  R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R'.comap i : Set A.K) ∪
    {μ ^ M * i g / i f, (μ ^ M * i g / i f)⁻¹})))

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsDescendedModelOfWall : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  ∃ r₀ : Desingularization.LogRegularModels.IdealSheaf k A.K, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) r₀ ∧ Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) r₀ A.uniformizerIdeal ∧
    ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b)) (Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) r₀)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsBlowupOfPullback : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ r : Desingularization.LogRegularModels.IdealSheaf k A.K, A.IsStable r →
  (∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup A.space r) →
  ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b))
end Desingularization.SemistableReduction.BallFamilies
