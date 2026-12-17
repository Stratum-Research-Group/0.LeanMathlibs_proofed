import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.NearnessOfBallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemma
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_le_max_of_bound_on_ball (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j j' : S →+* WittVector p O}
    {τ τ' : Fin n → O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ') (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1) (f : S)
    (sb : ℝ≥0) (hbd : ∀ (j₂ : S →+* WittVector p O) (τ₂ : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j₂ < 1 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (C.equation p)) (j₂ f) ≤ sb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' f) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) (j f)) (sb * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j') := by
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C j
  obtain ⟨h, hΦ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S C j τ J hj hJ
  obtain ⟨ε, ψ, hε, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hAC C j j' τ τ' J hj hj' hJ hc hd
  obtain ⟨hlift2, hrad⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C j τ J ε ψ hj hJ hε
  have hd2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j (ψ.toRingHom.comp J) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift V n S hAC C j j j' (ψ.toRingHom.comp J) τ τ τ' τ hj hj hj' hlift2
      (fun s => by simp) (fun s => by
        have := (Ideal.neg_mem_iff _).2 (hcong s)
        simpa using this) hc hd
  rw [hd2] at hrad
  have hπ₀ : V.v (∏ i, τ i ^ C.α i) < 1 := hj.2.2
  have hbd' : ∀ ε' ψ', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' < 1 →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (ψ' (J f)) ≤ sb := by
    intro ε' ψ' hb hr
    obtain ⟨hL2, hr2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C j τ J ε' ψ' hj hJ hb
    rw [← hΦ]
    exact hbd (ψ'.toRingHom.comp J) τ hL2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.near_comp_of_isBallPoint V hJ hb) (by rw [hr2]; exact hr)
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemma V n (∏ i, τ i ^ C.α i) h (J f) 1 sb hπ₀ one_pos le_rfl hbd' ε ψ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n) hε (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.isOpenUnitBallPoint_constantCoeffAlgHom V n) (by rw [← hrad]; exact hd)
  rw [← hΦ, mul_one, mul_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply,
    hJ.1, hJ.1, ← hrad] at key
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (J (C.equation p))) (ψ (J f)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j' f) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq V hspan]
    have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C j' τ' hj'
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd').2.2.2.2.2.2.1 (ψ (J f)) (j' f) (by
      have := (Ideal.neg_mem_iff _).2 (hcong f)
      simpa using this)
  rw [e1] at key
  exact key

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.schwarz_lemma_on_charts (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemmaOnCharts.{u} p := by
  intro V I O _ _ _ Vp hAC _ χ j j' hj hj' hc hd s hs
  have hs0 : 0 ≤ s := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.untiltIdealNorm_nonneg Vp χ j I).trans
    (hs j hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.sameCentre_refl Vp j)
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.untiltDistance_self, NNReal.coe_zero]; exact zero_lt_one))
  obtain ⟨⟨τ, hL⟩, -⟩ := hj
  obtain ⟨⟨τ', hL'⟩, -⟩ := hj'
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := by exact_mod_cast hd
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_le Vp χ j' I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.zero_mem_idealOfSpec _) fun f hf => ?_
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.untiltNorm_le_max_of_bound_on_ball Vp hAC χ.C hL hL' hc hd1 f s.toNNReal (fun j₂ τ₂ hL₂ hc₂ hd₂ => by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j₂ I hf
    have h2 := hs j₂ ⟨⟨τ₂, hL₂⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ.n χ.S χ.C j₂ τ₂ hL₂⟩ hc₂
      (by exact_mod_cast hd₂)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]
    exact h1.trans h2)
  have key' := NNReal.coe_le_coe.mpr key
  push_cast [Real.coe_toNNReal _ hs0] at key'
  exact key'.trans (max_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j I hf) le_rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.SchwarzLemma
