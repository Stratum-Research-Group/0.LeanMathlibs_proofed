import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TransportLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (κ : K ≃ₐ[k] K')

theorem hasLogCoordinatesAtCenter_mapIdeal (hB : SpecLocalizationProperties vk) {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint vk K} {ζ' : SeminormPoint vk K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {s : IdealSheaf vk K} (hg : HasLogCoordinatesAtCenter F s ζ) :
    HasLogCoordinatesAtCenter F' (mapIdeal κ s) ζ' := by
  obtain ⟨R, ⟨hR, hc⟩, ⟨C⟩⟩ := hg
  refine ⟨mapSubalgebra κ R, ⟨?_, (hasCenter_mapSubalgebra_iff κ h).2 hc⟩, ⟨transportLogCoord κ C ?_⟩⟩
  · rw [hF.X]; exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · rw [hF.pullback_boundaryIdeal, mapIdeal_apply_mapSubalgebra]

theorem modelBoundsIdealAt_mapIdeal (hB : SpecLocalizationProperties vk) {j j' : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K' j'} (hF : FramesCorrespond F F' κ)
    {ζ : SeminormPoint vk K} {ζ' : SeminormPoint vk K'} (h : IsRestriction (κ : K →ₐ[k] K') ζ' ζ) {I J : IdealSheaf vk K} (hp : ModelBoundsIdealAt F I J ζ) :
    ModelBoundsIdealAt F' (mapIdeal κ I) (mapIdeal κ J) ζ' := by
  obtain ⟨R, hR, hc, hT⟩ := hp
  refine ⟨mapSubalgebra κ R, ?_, (hasCenter_mapSubalgebra_iff κ h).2 hc, ?_⟩
  · rw [hF.X]; exact mapSubalgebra_mem_normalizedBlowup κ hB hR
  · refine hasLogTaylorExpansion_mapSubalgebra κ (by rw [hF.pullback_boundaryIdeal, mapIdeal_apply_mapSubalgebra]) (fun σ τ hτ f hf => ?_) hT
    rw [hF.X, ← mapIdeal_pullback, mapIdeal_apply_mapSubalgebra, mem_image_iff_symm_apply_mem] at hf
    have := hτ _ hf
    have e := transportTaylor_apply κ τ (κ.symm f)
    simp only [AlgEquiv.apply_symm_apply] at e
    rw [e, gaussNorm_map_of_isRestriction κ h, hF.X, idealNorm_mapSpace κ h]
    exact this

theorem isInvariantUnderUnitBalls_mapIdeal (hL : CubeTowers.AlgebraicLemmas vk) {B B' : LocalizedFrame vk} (κ : B.K ≃ₐ[k] B'.K) (hF : FramesCorrespond B.F B'.F κ)
    {ζ : B.Point} {ζ' : B'.Point} (h : IsRestriction (κ : B.K →ₐ[k] B'.K) ζ' ζ) {s : IdealSheaf vk B.K} (hs : IsInvariantUnderUnitBalls B s ζ) :
    IsInvariantUnderUnitBalls B' (mapIdeal κ s) ζ' := by
  refine ⟨hasLogCoordinatesAtCenter_mapIdeal κ hL.base hF h hs.1, fun J' hJ' => ?_⟩
  have hJ : B.F.IsAdmissibleIdeal B.variety (mapIdeal κ.symm J') := isAdmissibleIdeal_mapIdeal κ.symm hL.base hL.grad hF.symm hJ'
  have hp := modelBoundsIdealAt_mapIdeal κ hL.base hF h (hs.2 _ hJ)
  have e : mapIdeal κ (mapIdeal κ.symm J') = J' := by
    have h2 := mapIdeal_symm_mapIdeal κ.symm J'
    simpa using h2
  rw [e] at hp
  exact hp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints
