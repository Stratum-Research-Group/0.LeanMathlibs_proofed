import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ClosedPointsOfUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.SameCenterComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallsTubesAndWindowUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.MoveLiftProperties
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallSurjectivityCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.SameDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.StrictMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SurjectivityOfBallPullback
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_pullback_surjective_of_chart_lift (p : ℕ) [Fact p.Prime] (hCO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointsLiftAlongSmooth.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.ChartPointHasImageOfWindowDataHom.{u} p := by
  intro s X X' f hf O _ _ _ Vp hAC hF1 χ' L' γ' hχ' j hj
  have hξ := hj.2
  have hz' : χ'.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j))).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hξ)) ∈
      (X'.π.support : Set X'.V) := by
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltPoint_closedPoint_mem_support Vp χ' X'.π X'.B (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltMoves.isStrict_of_isStrictWithColors hχ') j hj
  have hz : f.base (χ'.c.base ((Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j))).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hξ))) ∈
      (X.π.support : Set X.V) := by
    have h := hz'
    rw [hf.1.2.1, Scheme.IdealSheafData.support_comap] at h
    exact h
  obtain ⟨χ, L, γ, hχ, -, ⟨w₁, hw₁⟩, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p) s X ⊤ _ trivial hz
  obtain ⟨χ'', L'', γ'', w'', hχ'', -, -, hO1, hO2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.chart_points_compatible_under_windowDataHoms p s X X' X' f (𝟙 _) hf
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.isMorphism_id X') χ L γ hχ χ' L' γ' hχ' _ hz' w₁ _ hw₁ rfl
  obtain ⟨Φ, φq, φb, hq, hb, hc, -, hsm, hcol⟩ := hO1
  obtain ⟨Φ', φq', -, hq', -, hc', hpt', -, -⟩ := hO2
  obtain ⟨j'', hj'', hsp'', hcg''⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.exists_chart_point_lift Vp hAC hF1 χ' χ'' Φ' φq' hq' hc' j hj w'' hpt'
  have hI1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X'.V) χ'' j'' χ' j :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 _) χ'' χ' Φ'.Φ φq' hq' hc'.symm j'' j hsp'' hcg''
  have hI2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X'.V ≫ f) χ'' j'' χ (j''.comp Φ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 _ ≫ f) χ'' χ Φ.Φ φq hq (by rw [Category.id_comp]; exact hc.symm) j''
      (j''.comp Φ.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.span_chart_equation_comp Φ j'').symm (fun x => by simp)
  have hImg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver f χ' j χ (j''.comp Φ.Φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hI1 hI2
  have hnormR : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((j''.comp Φ.Φ) (χ.C.equation p)) ((j''.comp Φ.Φ) (∏ l, χ.C.coord l ^ γ l)) : ℝ) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ'.C.equation p)) (j (∏ l, χ'.C.coord l ^ γ' l)) := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltIdealNorm_monomial_ideal Vp hχ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltIdealNorm_monomial_ideal Vp hχ', hf.2.1]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f X.Tm χ' j χ _ hImg).symm
  have hnorm := NNReal.coe_injective hnormR
  refine ⟨χ, L, γ, hχ, j''.comp Φ.Φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp Vp Φ hj'', hnorm, hImg, ?_⟩
  intro i'' hi'' hsc hd
  obtain ⟨j3, hj3, hsc3, hd3, hsp3, hcg3⟩ := hCO s X X' f hf χ L γ hχ χ'' L'' γ'' hχ'' Φ φq φb hq hb hc hsm hcol
    O Vp hAC hF1 j'' hj'' i'' hi'' hsc hd
  have hr1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltNorm_monomial_lt_one Vp hχ' hj
  refine ⟨j3.comp Φ'.Φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp Vp Φ' hj3,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_trans Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_of_sub_mem Vp hξ (j₂ := j''.comp Φ'.Φ) hcg'') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_comp Vp Φ'.Φ hsc3), ?_, ?_⟩
  · obtain ⟨τa, hLa⟩ := hj''.1
    obtain ⟨τb, hLb⟩ := hj3.1
    obtain ⟨τc, hLc⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp Vp Φ' hj'').1
    obtain ⟨τd, hLd⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp Vp Φ' hj3).1
    obtain ⟨τe, hLe⟩ := hj.1
    have hd3' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j'' j3 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ'.C.equation p)) (j (∏ l, χ'.C.coord l ^ γ' l)) := by
      rw [← hnormR]; exact hd3
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j'' j3 < 1 := by
      have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ''.C j'' j3 : ℝ) < 1 := lt_of_le_of_lt hd3' (by exact_mod_cast hr1)
      exact_mod_cast this
    obtain ⟨hscc, hdle⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality (V := Vp) (n := χ'.n) (n' := χ''.n) (S := χ'.S) (S' := χ''.S) hAC
      χ'.C χ''.C Φ' j'' j3 τa τb hLa hLb hsc3 hlt
    have hmem : ∀ x, j x - (j''.comp Φ'.Φ) x ∈ Ideal.span {(j''.comp Φ'.Φ) (χ'.C.equation p)} := by
      intro x
      rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.span_chart_equation_comp Φ' j'', hsp'']
      have := neg_mem (hcg'' x)
      rwa [neg_sub] at this
    have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift (V := Vp) (n := χ'.n) (S := χ'.S) hAC χ'.C (j''.comp Φ'.Φ) j
      (j3.comp Φ'.Φ) (j3.comp Φ'.Φ) τc τe τd τd hLc hLe hLd hLd hmem (fun x => by simp) hscc
      (lt_of_le_of_lt hdle hlt)
    rw [heq]
    exact le_trans (by exact_mod_cast hdle) hd3'
  · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X'.V) χ'' j3 χ' (j3.comp Φ'.Φ) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 _) χ'' χ' Φ'.Φ φq' hq' hc'.symm j3 (j3.comp Φ'.Φ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.span_chart_equation_comp Φ' j3).symm
        (fun x => by simp)
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 X'.V ≫ f) χ'' j3 χ i'' :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.isImagePoint_of_reduction (𝟙 _ ≫ f) χ'' χ Φ.Φ φq hq (by rw [Category.id_comp]; exact hc.symm) j3 i''
        hsp3 hcg3
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp h1 h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SurjectivityOfBallPullback
