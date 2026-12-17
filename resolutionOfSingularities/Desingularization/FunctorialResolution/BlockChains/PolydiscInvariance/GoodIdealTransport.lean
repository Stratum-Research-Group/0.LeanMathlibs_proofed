import Desingularization.SemistableReduction.PolydiscInvariance.GoodIdealTransport
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isInvariantUnderUnitBall_mapIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {B B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (κ : B.K ≃ₐ[k] B'.K) (hF : FramesCorrespond B.F B'.F κ)
    {ζ : B.Point} {ζ' : B'.Point} (h : IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ) {s : Desingularization.LogRegularModels.IdealSheaf k B.K} (hs : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B s ζ) :
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall B' (mapIdeal κ s) ζ' := by
  refine ⟨isGoodAtCenter_mapIdeal κ hL.base hF h hs.1, fun J' hJ' => ?_⟩
  have hJ : B.F.IsAdmissibleIdeal B.space (mapIdeal κ.symm J') := isAdmissibleIdeal_mapIdeal κ.symm hL.base hL.grad hF.symm hJ'
  have hp := modelBoundsTaylorNorm_mapIdeal κ hL.base hF h (hs.2 _ hJ)
  have e : mapIdeal κ (mapIdeal κ.symm J') = J' := by
    have := mapIdeal_symm_mapIdeal κ.symm J'
    simpa using this
  rw [e] at hp
  exact hp

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
