import Desingularization.SemistableReduction.LocalDominatingModels.GammaRadiusCongr
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.StableIdealOfGammaRadius
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.gammaRadius_congr (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s s' J : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (ν : ℕ)
    (hD : ∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) (hB : ballSup A.F s' J 1 w = ballSup A.F s J 1 w) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' J ν w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s J ν w := by
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius
  simp only [hD, hB]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.tube_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {t : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) :
    A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space t) = A.F.tube A.space :=
  (L.model.var (L.model.isModel_blowup (L.model.self A.F).1 ht)).2.2.2.2.1

end Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
