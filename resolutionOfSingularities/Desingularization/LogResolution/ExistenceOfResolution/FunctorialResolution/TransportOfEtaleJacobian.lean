import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.TransportOfEtaleOverIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BallSubsetOfJacobianNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransportOfEtaleJacobian
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.etale_over_iso_of_jacobian (hJac : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.EtaleJacobianUnitNorm.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.NearbyPointsTransportAcrossCharts.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ L γ h χ' L' γ' h' j j' cj cj' ov jQ cQ SC hd
  obtain ⟨Φ, φq, φb, hq, hb, hc, hsm, hcol, hsd⟩ := ov
  obtain ⟨hn, hJ⟩ := hJac s X O Vp hAC hSF χ L γ h χ' L' γ' h' Φ φq φb hq hb hc hsm hcol
  obtain ⟨τ', hl'⟩ := cj'.1
  obtain ⟨J', hJ'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ'.n χ'.S χ'.C j').1
  obtain ⟨Jj, hJj⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C (j'.comp Φ.Φ)).1
  obtain ⟨-, E, hE0, hE, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality Vp χ.n χ.S χ'.n χ'.S χ.C χ'.C Φ j' τ' J' Jj hl' hJ' hJj
  have hm := hJ j' cj' J' E hJ' hE0 hE
  obtain ⟨τ, hl⟩ := cj.1
  obtain ⟨τQ, hlQ⟩ := cQ.1
  have cP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ χ' Φ j' cj'
  obtain ⟨τP, hlP⟩ := cP.1
  have SP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j'.comp Φ.Φ) j := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_of_sub_mem Vp cj.2 hsd.2
  have SPQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j'.comp Φ.Φ) jQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_trans Vp SP SC
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j jQ < 1 := by exact_mod_cast hd
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ.n χ.S hAC χ.C j (j'.comp Φ.Φ) jQ jQ τ τP τQ τQ hl hlP hlQ hlQ
    (fun x => by rw [← neg_sub]; exact neg_mem (hsd.2 x))
    (fun x => by rw [sub_self]; exact zero_mem _) SC hd1
  have hdd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C (j'.comp Φ.Φ) jQ <
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.jacobianDet hn E) ^ 2 := by
    rw [hm, one_pow, heq]; exact hd1
  obtain ⟨jQ', τQ', hlQ', SQ', hdQ', hsp, hcg⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.exists_isPointLift_chartDist_mul_le Vp hAC hn χ.C χ'.C Φ j' τ' J' E hl' hJ' hE0 hE jQ τQ hlQ SPQ hdd
  refine ⟨jQ', ⟨⟨τQ', hlQ'⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ'.n χ'.S χ'.C jQ' τQ' hlQ'⟩, ?_, SQ', ?_⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.definesSamePoint_of_chart_over X χ L χ' L' jQ jQ'
      ⟨Φ, φq, φb, hq, hb, hc, hsm, hcol, ?_, ?_⟩
    · exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.span_chart_equation_comp_logLift χ.C χ'.C Φ jQ').trans hsp).symm
    · intro x; rw [← neg_sub]; exact neg_mem (hcg x)
  · rw [hm, mul_one, heq] at hdQ'; exact hdQ'

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_transport_of_etale_jacobian (p : ℕ) [Fact p.Prime] (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.EtaleJacobianUnitNorm.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_transport_of_etale_over_iso p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.etale_over_iso_of_jacobian hJ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransportOfEtaleJacobian
