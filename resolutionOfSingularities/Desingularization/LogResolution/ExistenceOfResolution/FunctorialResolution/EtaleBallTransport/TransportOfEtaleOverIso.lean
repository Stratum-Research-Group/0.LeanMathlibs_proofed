import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.LogLiftComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.RelocationToCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowExistenceAndGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.SamePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.LiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.TransportOfEtaleOverIso
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.valuation_constantCoeff_lt_one_of_mem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ x : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hx : x ∈ Ideal.span {ξ}) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hp : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  have e : WittVector.constantCoeff (c * (WittVector.teichmuller p a + (p : WittVector p O) * w)) =
      WittVector.constantCoeff c * a := by
    rw [map_mul, map_add, map_mul, hp, zero_mul, add_zero, WittVector.constantCoeff_apply (x := WittVector.teichmuller p a),
      WittVector.teichmuller_coeff_zero]
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_of_sub_mem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j j' : S →+* WittVector p O} {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (h : ∀ s, j' s - j s ∈ Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j' :=
  fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.valuation_constantCoeff_lt_one_of_mem Vp hξ (h s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_trans (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j₁ j₂ j₃ : S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₂) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₂ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₃ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.hasSameCenter_iff] at h₁ h₂ ⊢
  exact fun s => (h₁ s).trans (h₂ s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ball_transport_of_etale_over_iso (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.NearbyPointsTransportAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p := by
  intro s X O _ _ _ Vp hAC hSF χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ j₁ j₁' j₂ c₁ c₁' c₂ P S₁ hd
  obtain ⟨χ', L', γ', j', h', c', ov₁, ov₂⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.same_point_on_two_strict_charts p s X χ₁ L₁ γ₁ h₁ χ₂ L₂ γ₂ h₂ O Vp hAC hSF j₁ j₂ c₁ c₂ P
  obtain ⟨jQ, cQ, PQ, SQ, dQ⟩ := hE s X O Vp hAC hSF χ₁ L₁ γ₁ h₁ χ' L' γ' h' j₁ j' c₁ c' ov₁ j₁' c₁' S₁ hd
  obtain ⟨Φ, φq, φb, hq, hb, hc, hsm, hcol, hsd⟩ := ov₂
  have hdQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j' jQ < 1 := by
    have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ'.C j' jQ : ℝ) < 1 := lt_of_le_of_lt (by exact_mod_cast dQ) hd
    exact_mod_cast this
  obtain ⟨τ', hl'⟩ := c'.1
  obtain ⟨τQ, hlQ⟩ := cQ.1
  obtain ⟨hSF2, hdF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistFunctoriality Vp χ₂.n χ₂.S χ'.n χ'.S hAC χ₂.C χ'.C Φ j' jQ τ' τQ hl' hlQ SQ hdQ
  have cP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ (j'.comp Φ.Φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ₂ χ' Φ j' c'
  have cQ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ (jQ.comp Φ.Φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.isChartUntiltPoint_comp_logLift Vp χ₂ χ' Φ jQ cQ
  obtain ⟨τP, hlP⟩ := cP.1
  obtain ⟨τQ₂, hlQ₂⟩ := cQ₂.1
  obtain ⟨τ₂, hl₂⟩ := c₂.1
  have hd₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ₂.C (j'.comp Φ.Φ) (jQ.comp Φ.Φ) < 1 := lt_of_le_of_lt hdF hdQ
  have hmod : ∀ x, j₂ x - (j'.comp Φ.Φ) x ∈ Ideal.span {(j'.comp Φ.Φ) (χ₂.C.equation p)} := by
    intro x; rw [← hsd.1]; exact hsd.2 x
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ₂.n χ₂.S hAC χ₂.C (j'.comp Φ.Φ) j₂ (jQ.comp Φ.Φ) (jQ.comp Φ.Φ) τP τ₂ τQ₂ τQ₂
    hlP hl₂ hlQ₂ hlQ₂ hmod (fun x => by rw [sub_self]; exact zero_mem _) hSF2 hd₂
  have S₂P : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₂ (j'.comp Φ.Φ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_of_sub_mem Vp c₂.2 (fun x => by rw [← neg_sub]; exact neg_mem (hsd.2 x))
  refine ⟨jQ.comp Φ.Φ, cQ₂, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.hasSameCenter_trans Vp S₂P hSF2, ?_⟩
  · have hov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealChartIndependence.IsLogLiftOver X χ₂ L₂ χ' L' (jQ.comp Φ.Φ) jQ :=
      ⟨Φ, φq, φb, hq, hb, hc, hsm, hcol, ⟨rfl, fun x => by rw [sub_self]; exact zero_mem _⟩⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometry.isSamePoint_trans PQ
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointRelocation.same_untilt_point_symm χ₂ χ' _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.definesSamePoint_of_chart_over X χ₂ L₂ χ' L' _ _ hov))
  · rw [heq]; exact hdF.trans dQ

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ball_transport_of_etale_over_iso (p : ℕ) [Fact p.Prime] (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.NearbyPointsTransportAcrossCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartsBallTransport.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ball_transport_of_etale_over_iso hE

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.TransportOfEtaleOverIso
