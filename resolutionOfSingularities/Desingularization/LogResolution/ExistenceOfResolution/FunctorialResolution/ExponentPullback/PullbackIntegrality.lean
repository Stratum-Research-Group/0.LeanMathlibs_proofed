import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.PullbackIntegrality
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.parameter_projection_comap {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') :
    Er'.boundaryIdeal = Er.boundaryIdeal.comap f' := by
  obtain ⟨v, hv, hfv⟩ := hf.2.2.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.principalIdealSheafComap]
  have hv' : f'.appTop Er.boundaryFunction = v * Er'.boundaryFunction := hfv
  rw [hv', Ideal.span_singleton_mul_left_unit hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.not_onFiber_top {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (j : χ.S →+* WittVector p O) (hs : χ.IsStrictForRootedSetup Er) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j ⊤ := by
  intro h
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_boundary_mem_Ioo Vp χ j Er.boundaryIdeal Er.colorDivisor hs hP).1
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltIdealNorm_mono Vp χ j (le_top : Er.boundaryIdeal ≤ ⊤)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt at h
  linarith

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponent_pullback_integrality {p : ℕ} [Fact p.Prime] (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ExponentConditionComap.{u} p := by
  intro Er Er' f' hf hr hc h hX O _ _ _ Vp hAC hS χ₁ j₁ hst₁ hP₁ hAd₁ hF₁ h1
  obtain ⟨χ, j, hst, hP, hAd, hi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_adapted_strict_chart p) Er f'
    Er'.boundaryIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.parameter_projection_comap f' hf) Er'.colorDivisor Vp hAC hS χ₁ hst₁ j₁ hP₁
  have eT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage f' hf Vp χ₁ j₁ χ j hi
  have hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormVanishesAt Vp χ j Er.I := by
    rw [hf.2.2.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.untiltIdealNorm_comap_eq_zero_iff Vp f' Er.I hi] at hF₁
    exact hF₁
  rcases hc with hc | hc
  · obtain ⟨-, -, eψ⟩ := hJ Er Er' f' hf hr hc 3 0 le_rfl O Vp χ₁ j₁ χ j hst₁ hst hP₁ hP hAd₁ hAd hi
    have hx := hX O Vp hAC hS χ j hst hP hAd hF (eT ▸ h1)
    rw [eT, hc, eψ hF]
    exact hx
  · exact absurd (hc ▸ hF₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.not_onFiber_top Vp Er' χ₁ j₁ hst₁ hP₁)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.PullbackIntegrality
