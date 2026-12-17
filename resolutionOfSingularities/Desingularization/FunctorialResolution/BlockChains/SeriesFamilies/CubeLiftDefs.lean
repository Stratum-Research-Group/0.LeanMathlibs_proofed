import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.BallFamilies
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'), IsCubeVariables i v N → F'.X = cubeExtensionSpace i A.F.X A.F.π v N →
  F'.π = pullAlong i A.F.X A.F.π → ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
    (∀ R' ∈ F'.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap i), InducesFixing i v p p') ∧
      (∀ p ∈ m.presentationsAt (R'.comap i), ∃ p' ∈ m'.presentationsAt R', InducesFixing i v p p')) ∧
    m'.IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π) ∧
    (∀ l, (m'.p l).T = 0 ∨ ∀ R' ∈ Desingularization.LogRegularModels.spec (m'.A l), (m'.p l).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R')

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeChainLifts : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j') (σ : Fin j' ≃ Fin A.j ⊕ ι), IsCubeVariables i v N →
  F'.X = cubeExtensionSpace i A.F.X A.F.π v N → F'.π = pullAlong i A.F.X A.F.π →
  (∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e) →
  ∃ c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X, LiftsChain i v A.c.M c'.M
end Desingularization.SemistableReduction.BallFamilies
