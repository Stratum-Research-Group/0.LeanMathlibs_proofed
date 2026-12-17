import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModelDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r c m : ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ → IsPrincipalUniformizer F' →
  Desingularization.LogRegularModels.IsCoherentIdeal A.space φ → (∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ φ R → IsCutOutByBoundary A.F.π ξ R r c) → (1 : A.K) ∈ φ ξ → A.CodimLE m →
  ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfDominatingModel : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j) (W V : Desingularization.LogRegularModels.Model k K) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) (m : ℕ), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → F'.G = F.G → LiesOver F'.X V →
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c F'.X → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.SamePresentations c c' → (∀ R ∈ F'.X, F'.π R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) →
  (∀ w ∈ F.tube V, c.CodimLE V w m) → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ m, A.CodimLE m → B.CodimLE m

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (W V : Desingularization.LogRegularModels.Model k K) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V),
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByInvariantCharts V →
  (c.IsStable V (complementIdeal V {R ∈ V | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R}) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V (complementIdeal V {R ∈ V | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R})) ∧
  (c.IsStable V (complementIdeal V {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R}) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V (complementIdeal V {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R})) ∧
  F.G.IsCoveredByInvariantCharts {R ∈ V | IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R}

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K) (J : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s) →
  V.Nonempty → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable A.c V J → Desingularization.LogRegularModels.IsCosupportedIn V J A.uniformizerIdeal → ∃ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable I ∧
    Desingularization.LogRegularModels.normalizedBlowup A.space I = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.extendByClosure V J) ∧ ∀ R ∈ V, Desingularization.LogRegularModels.pullback A.space I R = mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback A.space s) d) J R

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialIsQuotientOfStable : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, ∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R,
  ∃ (I J : Desingularization.LogRegularModels.IdealSheaf k A.K) (b : A.K), A.IsStable I ∧ A.IsStable J ∧ b ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space I R = Desingularization.LogRegularModels.spanIn R {m * b} ∧ Desingularization.LogRegularModels.pullback A.space J R = Desingularization.LogRegularModels.spanIn R {b}

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableSncRefinement : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → ∃ s', A.IsStable s' ∧ LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space s') (Desingularization.LogRegularModels.normalizedBlowup A.space s) ∧
  (∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s') ∧
  ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R' ∧ IsLogBlowupPoint A.uniformizerIdeal R R'

end Desingularization.SemistableReduction.BallFamilies
