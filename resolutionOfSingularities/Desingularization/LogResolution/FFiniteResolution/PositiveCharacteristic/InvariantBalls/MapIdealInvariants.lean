import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MapLogCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem isLogRegularAtCenter_mapIdeal (hB : SubalgebraSpecProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {s : IdealSheaf k K} (hg : IsLogRegularAtCenter F s ζ) :
    IsLogRegularAtCenter F' (mapIdeal κ s) ζ' := by
  obtain ⟨R, ⟨hR, hc⟩, ⟨C⟩⟩ := hg
  refine ⟨mapSubalgebra κ R, ⟨?_, (hasCenter_mapSubalgebra_iff κ h).2 hc⟩, ⟨mapLogCoord κ C ?_⟩⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]

theorem modelControlsIdealAt_mapIdeal (hB : SubalgebraSpecProperties k) {j j' : ℕ} {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint k K} {ζ' : SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {I J : IdealSheaf k K} (hp : ModelControlsIdealAt F I J ζ) :
    ModelControlsIdealAt F' (mapIdeal κ I) (mapIdeal κ J) ζ' := by
  obtain ⟨R, hR, hc, hT⟩ := hp
  refine ⟨mapSubalgebra κ R, ?_, (hasCenter_mapSubalgebra_iff κ h).2 hc, ?_⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · refine hasTaylorFamily_mapSubalgebra κ (by rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]) (fun σ τ hτ f hf => ?_) hT
    rw [hF.X, ← mapIdeal_pullback, mapIdeal_mapSubalgebra, mem_image_iff_symm_mem] at hf
    have hx := hτ _ hf
    have e := mapTaylor_apply κ τ (κ.symm f)
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, gaussNorm_map_of_isRestriction κ h, hF.X, idealNorm_mapSpace κ h]
    exact hx

theorem isInvariantUnderUnitBall_mapIdeal (hL : BallAppending.CommutativeAlgebraHypotheses k) {B B' : LocalizedFrame k} (κ : B.K ≃ₐ[k] B'.K) (hF : FramesCorrespond B.F B'.F κ)
    {ζ : B.Point} {ζ' : B'.Point} (h : IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ) {s : IdealSheaf k B.K} (hs : IsInvariantUnderUnitBall B s ζ) :
    IsInvariantUnderUnitBall B' (mapIdeal κ s) ζ' := by
  refine ⟨isLogRegularAtCenter_mapIdeal κ hL.base hF h hs.1, fun J' hJ' => ?_⟩
  have hJ : B.F.IsAdmissibleIdeal B.space (mapIdeal κ.symm J') := isAdmissibleIdeal_mapIdeal κ.symm hL.base hL.grad hF.symm hJ'
  have hp := modelControlsIdealAt_mapIdeal κ hL.base hF h (hs.2 _ hJ)
  have e : mapIdeal κ (mapIdeal κ.symm J') = J' := by
    have hs' := mapIdeal_symm_mapIdeal κ.symm J'
    simpa using hs'
  rw [e] at hp
  exact hp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormContinuousAlongGaussPoints
