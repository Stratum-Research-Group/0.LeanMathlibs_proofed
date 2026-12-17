import Desingularization.SemistableReduction.SeriesFamilies.MuGradingWall
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.Model k B.K :=
  {R' | R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ ∧ IsOnWall i A.space μ M a b R'}
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsMuPowerGrading : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N →
  ∃ G : Desingularization.LogRegularModels.TorusGrading k B.K 1, (∀ l, (G.pc l : Set B.K) = {x | HasMuWeight i μ (l 0) x}) ∧
    ∀ L (x : B.K), x ∈ B.F.G.pc L → ∃ e : ℤ, HasMuWeight i μ e x

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsInvariantOpen : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) ∧ B.F.G.IsCoveredByInvariantCharts (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorusIdealStrictlyStableOnWall : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ →
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable B.c (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (torificIdeal i μ M) ∧
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable B.c (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) ∧
  Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (torificIdeal i μ M) B.uniformizerIdeal ∧
  Desingularization.LogRegularModels.IsCosupportedIn (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M)) B.uniformizerIdeal

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ,
  ∃ f g : A.K, f ≠ 0 ∧ g ≠ 0 ∧ pullAlong i A.space a R' = Desingularization.LogRegularModels.spanIn R' {i f} ∧ pullAlong i A.space b R' = Desingularization.LogRegularModels.spanIn R' {i g} ∧
    Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i g / i f) ∧
    Desingularization.LogRegularModels.pullback A.space a (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) {f} ∧ Desingularization.LogRegularModels.pullback A.space b (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) {g}

end Desingularization.SemistableReduction.BallFamilies
