import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.ValuationCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuativePoints.ValuativeVarietyCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowIdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.LiftAlongPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.IdealBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.tiltIdeals_are_snc_inputs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltIdealsAreSncInputs.{u} p := by
  intro s T Θ X J _ _ χ L γ hχ tb Jb hJb
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_strict_normal_crossings p) X χ L γ hχ tb J Θ.D Jb hJb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.window_points_lift_of_point_lift_and_chart_points_lift (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ClosedPointsLiftAlongSmoothPullback.{u} p) (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLiftWithTiltPoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.WindowPointsLiftAlongFiniteTypePullback.{u} p := by
  intro s T hT Θ X X' f hf J hJ hA W W' ν ν' g hsq hν O _ _ _ Vp hAC hF χ L γ hχ tb Jb hJb j τb hj hc w w' hcen hw'
  obtain ⟨P₀, hP₀, hP₀c⟩ := hcen
  have hsm : Smooth f := hf.1.1
  obtain ⟨P₁, hP₁, hP₁c⟩ := hPL X.V X'.V W W' f ν ν' g hsq hsm hν ⟨X.str, X.crs.2.1⟩ O Vp hAC hF _ hj.2 P₀ w w'
    hP₀c hw'
  have hQ : (P₁ ≫ ν') ≫ f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
    rw [Category.assoc, ← hsq.w, ← Category.assoc, hP₁, hP₀]
  obtain ⟨χ', L', γ', hχ', Φ, φq, φb, hq, hb, hcc, hsmb, hcol, j', τb', hj', hc', hτ, e, heq⟩ :=
    hCU s X X' f hf O Vp hAC hF χ L γ hχ j τb hj hc (P₁ ≫ ν') hQ
  obtain ⟨tb'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilts_exist_on_strict_charts p s X' χ' L' γ' hχ'
  obtain ⟨-, hpts⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.chart_maps_preserve_untilt_points_of_smooth_cancel _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_of_comp_etale s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb hq hb hcc hsmb
  have hfb : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_tiltMap tb tb' φb hsmb
  have hcolb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap_preimage_color χ.C χ'.C L L' tb tb' φb hcol
  have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackIntegralClosure.isLocallyNoetherian_variety p tb.Vb
  have hsnc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.tiltIdeals_are_snc_inputs s T Θ X J hJ hA χ L γ hχ tb Jb hJb
  have hsupp : ((Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb)).support : Set tb'.Vb.X) ⊆ ⋃ m, tb'.colour χ'.C L' m := by
    intro y hy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.support_comap] at hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hJb.2.1 hy)
    exact Set.mem_iUnion.mpr ⟨m, by rw [hcolb m]; exact hm⟩
  have hJb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X' (J.comap f) Θ.D χ' L' tb' (Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb)) := by
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth _ Jb hJb.1, hsupp, ?_⟩
    intro O₂ _ _ _ Vp₂ hAC₂ hF₂ j₂ τb₂ hj₂ hc₂
    obtain ⟨hj3, hc3, hN, -⟩ := hpts O₂ Vp₂ hAC₂ hF₂ j₂ τb₂ hj₂ hc₂
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormFunctoriality.idealNormAt_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap, hJb.2.2 O₂ Vp₂ hAC₂ hF₂ _ _ hj3 hc3, hN J]
  refine ⟨χ', L', γ', hχ', tb', Jb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb), hJb', j', τb', hj', hc', ?_, ?_⟩
  · refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom) ≫ P₁, ?_, fun x hx => ?_⟩
    · rw [heq, Category.assoc]
    · have hx' : IsClosed ({(Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq e).toRingHom)).base x} :
          Set _) := by
        have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isClosedMap_spec_ringEquiv (Ideal.quotEquivOfEq e) _ hx
        rwa [Set.image_singleton] at this
      rw [Scheme.Hom.comp_apply, hP₁c _ hx']
  · refine ⟨hsnc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.sncInput_of_tilt_ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_strict_normal_crossings p) X' χ' L' γ' hχ' tb' (J.comap f) Θ.D _ hJb',
      tb'.Vb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tiltMap tb tb' φb, 𝟙 _, tb'.point τb', hfb, inferInstance, fun m => ?_, ?_, ?_, ?_⟩
    · rw [hcolb m]
      rfl
    · simp
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilt_point_comp_tiltMap, hτ]
    · exact Category.comp_id _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.window_points_lift_of_point_lift_and_exact_tilt (p : ℕ) [Fact p.Prime] (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ClosedPointsLiftAlongSmoothPullback.{u} p) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLift.{u} p)
    (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltPointsLiftExactly.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.WindowPointsLiftAlongFiniteTypePullback.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.window_points_lift_of_point_lift_and_chart_points_lift hPL (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.chart_points_lift_of_exact_tilt h1 hE)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_ideal_base_change_of_point_lifts (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.GoodPointsComapSmooth.{u})
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowPointsDescend.{u} p) (hPL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ClosedPointsLiftAlongSmoothPullback.{u} p) (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.ChartPointsLift.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.TiltPointsLiftExactly.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBaseChange.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_ideal_base_change_of_descent_and_lift p hCM hG hD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.window_points_lift_of_point_lift_and_exact_tilt p hPL h1 hE)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.IdealBaseChange
