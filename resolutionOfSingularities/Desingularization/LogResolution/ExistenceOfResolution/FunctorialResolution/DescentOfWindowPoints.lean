import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.SameDomainLinks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.TiltsOfStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.EtaleCancellation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.SmoothLinkInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.ChartsOverWindowData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.CommonSourceLinks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.SmoothLinkComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentOfWindowPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_points_descend_of_chart_maps_and_ball_pullback (p : ℕ) [Fact p.Prime] (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCommonChartOverAtPoint.{u} p) (hBP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallStableComapOfWindowDataHom.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.WindowPointsDescend.{u} p := by
  intro s T hT Θ X X' f hf J hJ hA O _ _ _ Vp hAC hSF χ' L' γ' hs' tb' Jb' hJb' j' τb' hj' hc'
  have hst' : χ'.IsStrict X'.π X'.B :=
    ⟨hs'.2.2.2.2.1, fun n => ⟨L' n, (hs'.2.2.2.2.2.2.2 n).1, (hs'.2.2.2.2.2.2.2 n).2⟩⟩
  obtain ⟨x0, hsp, hx0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ' X'.π X'.B hst' j' hj'
  have hz0 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ f).base x0 ∈ (X.π.support : Set X.V) := by
    rw [hf.1.2.1, Scheme.IdealSheafData.support_comap] at hx0
    exact hx0
  obtain ⟨χ₁, L₁, γ₁, h₁, hoi, hzr, tb₁, Jb₁, hJb₁, -⟩ := hA.2.2 _ hz0
  have hin : ∀ x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ f).base x ∈ Set.range χ₁.c.base := by
    intro x
    have := hoi
    exact ((hsp x).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j' ≫ f).base.hom.continuous).mem_open χ₁.c.isOpenEmbedding.isOpen_range hzr
  obtain ⟨χ'', L'', γ'', j'', hs'', hj'', ⟨Φ₂, φq₂, φb₂, a2, b2, c2, d2, e2, f2⟩, Φ₁, φq₁, φb₁, a1, b1, c1, d1, e1,
    espan, hupt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.exists_chart_over_of_windowDataHom hCM X X' f hf χ₁ L₁ γ₁ h₁ χ' L' γ' hs' O Vp hAC hSF j' hj' hin
  obtain ⟨tb''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.nonempty_tilt_of_strict_chart X' χ'' L'' γ'' hs''
  obtain ⟨τ'', hc''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_corresponding_tilt_point Vp hAC χ'' j'' hj''
  have hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ChartMapsPreserveUntiltPoints.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.chart_maps_preserve_untilt_points_of_smooth_cancel _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.smooth_of_comp_etale
  obtain ⟨hk₁, hck₁, hn₁, -⟩ := (hO s X X' f hf χ₁ L₁ γ₁ h₁ χ'' L'' γ'' hs'' Φ₁ φq₁ φb₁ a1 b1 c1 d1).2
    O Vp hAC hSF j'' τ'' hj'' hc''
  obtain ⟨hk₂, hck₂, hn₂, -⟩ := (hO s X' X' (𝟙 _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X') χ' L' γ' hs' χ'' L'' γ'' hs'' Φ₂ φq₂ φb₂ a2 b2 c2
    d2).2 O Vp hAC hSF j'' τ'' hj'' hc''
  have L1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColorCharts.isSmoothLink_of_sameDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_strict_normal_crossings p) X' (J.comap f) Θ.D (hBP s X X' f hf J hJ) χ' L' γ' hs' tb' Jb' hJb'
    Vp hAC hSF j' (j''.comp Φ₂.Φ) hj' hk₂ f2 τb' (τ''.comp φb₂) hc' hck₂
  have L2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.isSmoothLink_of_common_source X' X X' f (𝟙 _) hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X') J (J.comap f)
    (Scheme.IdealSheafData.comap_id _).symm Θ.D χ'' L'' γ'' hs'' tb'' χ₁ L₁ γ₁ h₁ tb₁ Jb₁ hJb₁
    Φ₁ φq₁ φb₁ a1 b1 c1 d1 e1 χ' L' γ' hs' tb' Jb' hJb' Φ₂ φq₂ φb₂ a2 b2 c2 d2 e2 O Vp τ'' hc''.1
  refine ⟨χ₁, L₁, γ₁, h₁, tb₁, Jb₁, hJb₁, j''.comp Φ₁.Φ, τ''.comp φb₁, hk₁, hck₁, ⟨espan, hupt⟩, fun K => ?_,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.isSmoothLink_trans L2 L1.symm⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPointDescent.untiltIdealNorm_eq_of_sameDomain Vp χ' j' (j''.comp Φ₂.Φ) f2, ← hn₂ (K.comap f), Scheme.IdealSheafData.comap_id, hn₁ K]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentOfWindowPoints
