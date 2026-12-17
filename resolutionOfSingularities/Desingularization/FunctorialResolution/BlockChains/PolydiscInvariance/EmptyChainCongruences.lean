import Desingularization.SemistableReduction.PolydiscInvariance.EmptyChainCongruences
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.GaussPointsOfGaussExtensions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

section
variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.emptyChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X where
  tor := c.tor
  isTor := c.isTor
  M := []
  πst := fun m hm => absurd hm (by simp)
  rad := fun m hm => absurd hm (by simp)
  commT := fun m hm => absurd hm (by simp)
  comm := List.Pairwise.nil
  unit := fun m hm => absurd hm (by simp)

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := { K := A.K, j := A.j, F := A.F, c := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.emptyChain A.F A.c, pp := A.pp }

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain_isStable_iff (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A).IsStable J ↔ A.F.IsAdmissibleIdeal A.space J :=
  ⟨fun h => h.1, fun h => ⟨h, fun m hm => absurd hm (List.not_mem_nil (a := m))⟩⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isCube_extendedFrame {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain A) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.withEmptyChain B) i v N :=
  ⟨hc.pos, hc.indep, hc.gen, hc.X_eq, hc.π_eq, hc.wt, List.Forall₂.nil⟩
end

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
