import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.Refinements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.ChartsOverWindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PushForwardOfNearbyPoints
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (f : X'.V ⟶ X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' f →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X' L' γ' →
  ∀ j j' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' →
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j j' : ℝ) < 1 →
    ∃ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ ∧
    ∃ i i' : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ i ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ i' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp i i' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C i i' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j j' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (i (χ.C.equation p)) (i (∏ l, χ.C.coord l ^ γ l)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ'.C.equation p)) (j (∏ l, χ'.C.coord l ^ γ' l)) ∧
      ∀ J : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j (J.comap f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ i J ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (J.comap f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ i' J

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nearby_chart_points_push_forward_of_chart_hom (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hBT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward.{u} p := by
  intro s X X' f hf O _ _ _ Vp hAC hSF χ' L' γ' hχ' j j' hj hj' hsc hd
  have hπ : X'.π = X.π.comap f := hf.1.2.1
  have hT : X'.Tm = X.Tm.comap f := hf.2.1
  have hst' : χ'.IsStrict X'.π X'.B :=
    ⟨hχ'.2.2.2.2.1, fun n => ⟨L' n, (hχ'.2.2.2.2.2.2.2 n).1, (hχ'.2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨x, hsp, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ' X'.π X'.B hst' j hj
  have hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j ≫ f).base x ∈ (X.π.support : Set X.V) := by
    rw [hπ, Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨χ, L, γ, w, hχ, hoi, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.exists_strict_chart_at (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) X _ hz
  have hin : ∀ y, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j ≫ f).base y ∈ Set.range χ.c.base := fun y =>
    ((hsp y).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j ≫ f).base.hom.continuous).mem_open (IsOpenImmersion.isOpen_range χ.c) ⟨w, hw⟩
  obtain ⟨χ'', L'', γ'', j'', hχ'', hj'', hov, Φ, φq, φb, hq, -, hc, -, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.exists_chart_over_of_windowDataHom hCM X X' f hf χ L γ hχ χ' L' γ' hχ' O Vp hAC hSF j hj hin
  have hsame : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ' χ'' j j'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.definesSamePoint_of_chart_over X' χ' L' χ'' L'' j j'' hov
  obtain ⟨j''', hj''', hsame', hsc'', hd''⟩ :=
    hBT s X' O Vp hAC hSF χ' L' γ' hχ' χ'' L'' γ'' hχ'' j j' j'' hj hj' hj'' hsame hsc hd
  obtain ⟨τ2, hL2⟩ := hj''.1
  obtain ⟨τ3, hL3⟩ := hj'''.1
  have hd3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j'' j''' < 1 := lt_of_le_of_lt hd'' (by exact_mod_cast hd)
  obtain ⟨hscI, hdI⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality Vp χ.n χ.S χ''.n χ''.S hAC χ.C χ''.C Φ j'' j''' τ2 τ3 hL2 hL3 hsc'' hd3
  have hJ : ∀ J : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j (J.comap f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ (j''.comp Φ.Φ) J ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (J.comap f) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ (j'''.comp Φ.Φ) J := fun J =>
    ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X'.V (J.comap f) O Vp χ' χ'' j j'' hj hj'' hsame).trans
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f J χ'' j'' χ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.image_point_comp_logLift f χ χ'' Φ φq hq hc j'')),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X'.V (J.comap f) O Vp χ' χ'' j' j''' hj' hj''' hsame').trans
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f J χ'' j''' χ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.image_point_comp_logLift f χ χ'' Φ φq hq hc j'''))⟩
  refine ⟨χ, L, γ, hχ, j''.comp Φ.Φ, j'''.comp Φ.Φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ χ'' Φ j'' hj'',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ χ'' Φ j''' hj''', hscI, hdI.trans hd'', ?_, hJ⟩
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.untiltIdealNorm_of_principal Vp χ (j''.comp Φ.Φ) X.Tm _ hχ.2.2.2.2.2.1
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.untiltIdealNorm_of_principal Vp χ' j X'.Tm _ hχ'.2.2.2.2.2.1
  have h3 := (hJ X.Tm).1
  rw [← hT, h1, h2] at h3
  exact NNReal.coe_injective h3.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_stable_comap_of_nearby_points (p : ℕ) [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallStableComapOfWindowDataHom.{u} p := by
  intro s X X' f hf J hJ
  obtain ⟨⟨hsm, hπ, hB⟩, hT, hr, hstr⟩ := hf
  obtain ⟨hicl, hsupp, hball⟩ := hJ
  have : Smooth f := hsm
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth f J hicl, ?_, ?_⟩
  · rw [hπ, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun x hx => hsupp hx
  · intro O _ _ _ Vp hAC hSF χ' L' γ' hχ' j j' hj hj' hsc hd
    have hd1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j j' : ℝ) < 1 :=
      lt_of_lt_of_le hd (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one Vp _ _)
    obtain ⟨χ, L, γ, hχ, i, i', hi, hi', hsc', hdle, hrad, hJ⟩ :=
      hP s X X' f ⟨⟨hsm, hπ, hB⟩, hT, hr, hstr⟩ O Vp hAC hSF χ' L' γ' hχ' j j' hj hj' hsc hd1
    rw [(hJ J).1, (hJ J).2]
    refine hball O Vp hAC hSF χ L γ hχ i i' hi hi' hsc' ?_
    rw [hrad]
    exact lt_of_le_of_lt (NNReal.coe_le_coe.2 hdle) hd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PushForwardOfNearbyPoints
