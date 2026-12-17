import Desingularization.SemistableReduction.PolydiscInvariance.LogCoordinateTransport
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem isGoodAtCenter_mapIdeal (hB : SubalgebraSpectrumProperties k) {j j' : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : Desingularization.LogRegularModels.SeminormPoint k K} {ζ' : Desingularization.LogRegularModels.SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hg : IsLogRegularAtCenterOnBlowup F s ζ) :
    IsLogRegularAtCenterOnBlowup F' (mapIdeal κ s) ζ' := by
  obtain ⟨R, ⟨hR, hc⟩, ⟨C⟩⟩ := hg
  refine ⟨mapSubalgebra κ R, ⟨?_, (hasCenter_mapSubalgebra_iff κ h).2 hc⟩, ⟨transportLogCoord κ C ?_⟩⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]

theorem modelBoundsTaylorNorm_mapIdeal (hB : SubalgebraSpectrumProperties k) {j j' : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : Desingularization.LogRegularModels.SeminormPoint k K} {ζ' : Desingularization.LogRegularModels.SeminormPoint k K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {I J : Desingularization.LogRegularModels.IdealSheaf k K} (hp : ModelBoundsTaylorNorm F I J ζ) :
    ModelBoundsTaylorNorm F' (mapIdeal κ I) (mapIdeal κ J) ζ' := by
  obtain ⟨R, hR, hc, hT⟩ := hp
  refine ⟨mapSubalgebra κ R, ?_, (hasCenter_mapSubalgebra_iff κ h).2 hc, ?_⟩
  · rw [hF.X]
    exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · refine hasLogTaylorExpansion_mapSubalgebra κ (by rw [hF.pullback_boundaryIdeal, mapIdeal_mapSubalgebra]) (fun σ τ hτ f hf => ?_) hT
    rw [hF.X, ← mapIdeal_pullback, mapIdeal_mapSubalgebra, mem_image_iff_symm_mem] at hf
    have hx := hτ _ hf
    have e := transportSeriesAlgHom_apply κ τ (κ.symm f)
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, gaussNorm_map κ h, hF.X, idealNorm_mapSpace κ h]
    exact hx

theorem isInvariantUnderUnitBall_mapIdeal (hL : Cubes.LocalAlgebraInputs k) {B B' : LocalizedFrame k} (κ : B.K ≃ₐ[k] B'.K) (hF : FramesCorrespond B.F B'.F κ)
    {ζ : B.Point} {ζ' : B'.Point} (h : IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ) {s : Desingularization.LogRegularModels.IdealSheaf k B.K} (hs : IsInvariantUnderUnitBall B s ζ) :
    IsInvariantUnderUnitBall B' (mapIdeal κ s) ζ' := by
  refine ⟨isGoodAtCenter_mapIdeal κ hL.base hF h hs.1, fun J' hJ' => ?_⟩
  have hJ : B.F.IsAdmissibleIdeal B.space (mapIdeal κ.symm J') := isAdmissibleIdeal_mapIdeal κ.symm hL.base hL.grad hF.symm hJ'
  have hp := modelBoundsTaylorNorm_mapIdeal κ hL.base hF h (hs.2 _ hJ)
  have e : mapIdeal κ (mapIdeal κ.symm J') = J' := by
    have := mapIdeal_symm_mapIdeal κ.symm J'
    simpa using this
  rw [e] at hp
  exact hp

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
