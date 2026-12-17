import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.AdmissibleConstants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.PrincipalizationInputs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowIdealComap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.LiftAlongPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.WindowPointsLiftAlongFiniteTypePullback (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T →
  ∀ (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f →
  ∀ J : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J →
  ∀ (W W' : Scheme.{u}) (ν : W ⟶ X.V) (ν' : W' ⟶ X'.V) (g : W' ⟶ W), IsPullback g ν' ν f → LocallyOfFiniteType ν →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Jb : tb.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J Θ.D χ L tb Jb →
  ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
  ∀ (w : W) (w' : W'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w → g.base w' = w →
  ∃ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' ∧
  ∃ (tb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ'.S) (Jb' : tb'.Vb.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X' (J.comap f) Θ.D χ' L' tb' Jb' ∧
  ∃ (j' : χ'.S →+* WittVector p O) (τb' : (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)}) →+* O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ'.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j') w' ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.IsSmoothLink (tb.colour χ.C L) Jb (tb'.colour χ'.C L') Jb' (tb.point τb) (tb'.point τb')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.locallyOfFiniteType_of_isNormalizedBlowup {S W : Scheme.{u}} [IsLocallyNoetherian S] {π : W ⟶ S} {I : S.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) : LocallyOfFiniteType π := by
  obtain ⟨B, b, ν, hb, hνb, hfin, -⟩ := h
  have : LocallyOfFiniteType b :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I from hb)
  have : IsFinite ν := hfin
  rw [← hνb]
  infer_instance

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.windowColor_lift_along_pullback (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.WindowPointsLiftAlongFiniteTypePullback.{u} p) {s : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T)
    (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V) (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f) (J : X.V.IdealSheafData)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants T Θ X J) {W W' : Scheme.{u}} {ν : W ⟶ X.V} {ν' : W' ⟶ X'.V} {g : W' ⟶ W}
    (hsq : IsPullback g ν' ν f) (hν : LocallyOfFiniteType ν) (m : ℕ) (w' : W')
    (hw : g.base w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X J ν m) : w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour T Θ X' (J.comap f) ν' m := by
  obtain ⟨O, i1, i2, i3, Vp, hAC, hF, χ, L, γ, hχ, tb, Jb, hJb, j, τb, hj, hc, hcen, ρ, hρ, hcl⟩ := hw
  obtain ⟨χ', L', γ', hχ', tb', Jb', hJb', j', τb', hj', hc', hcen', hL⟩ :=
    hU s T hT Θ X X' f hf J hJ hA W W' ν ν' g hsq hν O Vp hAC hF χ L γ hχ tb Jb hJb j τb hj hc _ w' hcen rfl
  exact ⟨O, i1, i2, i3, Vp, hAC, hF, χ', L', γ', hχ', tb', Jb', hJb', j', τb', hj', hc', hcen',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.color_eq_of_isSmoothLink hT hL Θ.m m ⟨ρ, hρ, hcl⟩⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_ideal_base_change_of_descent_and_lift (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.GoodPointsComapSmooth.{u})
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowPointsDescend.{u} p) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.WindowPointsLiftAlongFiniteTypePullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBaseChange.{u} p := by
  intro s T hT Θ X X' f hf J hJ hA
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isAdmissibleWindowConstants_comap hCM (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.chart_maps_preserve_untilt_points_of_smooth_cancel _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_of_comp_etale) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.tilts_exist_on_strict_charts p) hG _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.principalization_input_comap_smooth hT Θ X X' f hf J hA,
    fun K hK => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isWindowIdeal_comap hD hT Θ X X' f hf J hJ hA K hK, fun W W' ν ν' g hN hsq => ⟨?_, fun m => ?_⟩⟩⟩
  · have hsm : Smooth f := hf.1.1
    have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_windowData X
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isNormalizedBlowup_of_isPullback hN hsq
  · have hLN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLocallyNoetherian_windowData X
    have hν : LocallyOfFiniteType ν := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.locallyOfFiniteType_of_isNormalizedBlowup hN
    ext w'
    exact ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.windowColor_lift_along_pullback hU hT Θ X X' f hf J hJ hA hsq hν m w' h,
      fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.windowColor_comap hD hT Θ X X' f hf J hJ hA hsq m w' h⟩

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointLift.LiftAlongPullback
