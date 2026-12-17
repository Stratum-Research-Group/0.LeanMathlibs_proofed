import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.MonomialNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.SameCenterComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.CoordinateEmbeddings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.LiftsThroughChartMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.SurjectivityFromCoordinates
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.chartSurjective_of_coordinates (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.CoordinateChartsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointsLiftAlongSmooth.{u} p := by
  intro s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb h1 h2 h3 hsm hcol O _ _ _ Vp hAC hF1 j' hj' i'' hi'' hsc hd
  obtain ⟨S'', m, C'', Ψ, e, hinj, ht, hxs, hrng, hα, hg, je, hje⟩ :=
    hC s X X' f hf χ L γ hχ χ' L' γ' hχ' Φ φq φb h1 h2 h3 hsm hcol O Vp hAC hF1 j' hj'
  have hco : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding χ.C χ'.C Φ C'' Ψ e := ⟨hinj, ht, hxs, hrng, hα, hg⟩
  subst hje
  have hr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltNorm_monomial_lt_one Vp hχ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp Vp Φ hj')
  obtain ⟨⟨τ', hL'⟩, -⟩ := hj'
  obtain ⟨⟨τ'', hL''⟩, -⟩ := hi''
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C ((je.comp Ψ.Φ).comp Φ.Φ) i'' < 1 := by
    have hlt : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C ((je.comp Ψ.Φ).comp Φ.Φ) i'' : ℝ) < 1 :=
      lt_of_le_of_lt hd (by exact_mod_cast hr)
    exact_mod_cast hlt
  obtain ⟨j'', ⟨τ, hL⟩, hsc', hdle, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.exists_lift_through_chart_map Vp hAC hco je hL' i'' hL'' hsc hd1
  refine ⟨j'', ⟨⟨τ, hL⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ χ'.C j'' τ hL⟩, hsc', ?_, hspan, hcong⟩
  exact le_trans (by exact_mod_cast hdle) hd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.SurjectivityFromCoordinates
