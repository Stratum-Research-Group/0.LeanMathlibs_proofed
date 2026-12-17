import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonApproximationConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpenBallLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftUntilt
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNewtonApproximation.chartDist_congr (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (P f g : S →+* WittVector p O)
    (hs : Ideal.span {f (C.equation p)} = Ideal.span {g (C.equation p)})
    (hc : ∀ s, f s - g s ∈ Ideal.span {g (C.equation p)}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P g := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  congr 1
  funext i
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hs,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V (x := f (C.coord i) - P (C.coord i)) (y := g (C.coord i) - P (C.coord i))
      (by rw [sub_sub_sub_cancel_right]; exact hc _)]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsNewtonLiftUntilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNewtonApproximation V n S S' := by
  intro hac C C' L Del hDel j₁' τ₁' hL₁ hD₁ j τ₀ hL hDj hSC hdist
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  set P : S →+* WittVector p O := j₁'.comp L.Φ with hPdef
  obtain ⟨J', hJ'⟩ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S') C' j₁').1
  obtain ⟨J, hJ⟩ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S) C P).1
  obtain ⟨⟨τ, hLP, -⟩, E, hE0, hEt, hEs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality V n S n S' C C' L j₁' τ₁' J' J hL₁ hJ' hJ
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S C P τ J hLP hJ
  obtain ⟨h', hh'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S' C' j₁' τ₁' J' hL₁ hJ'
  have hjac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j₁' Del := hDel j₁' τ₁' J' E hL₁ hJ' hE0 hEt
  have hle1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁' (C'.equation p)) (j₁' Del) ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one hN hD₁ _
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P j < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁' (C'.equation p)) (j₁' Del) ^ 2 := by exact_mod_cast hdist
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P j < 1 := hd.trans_le (pow_le_one₀ zero_le hle1)
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hac C P j τ τ₀ J hLP hL hJ hSC hd1
  obtain ⟨-, hrad⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C P τ J ε ψ hLP hJ hψ
  have hradeq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P j := by
    rw [← hrad]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNewtonApproximation.chartDist_congr V C P _ _ hspan (fun s => by
      rw [← neg_mem_iff, neg_sub]; exact hcong s)
  have hcc : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (∏ i, τ i ^ C.α i) h) = j₁' L.v * j₁' (C'.equation p) := by
    rw [← hh, hJ.1, hPdef, RingHom.comp_apply, L.map_relation, map_mul]
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (∏ i, τ i ^ C.α i) h)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁' (C'.equation p)) := by
    rw [hcc]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogCoordinateNorm.untiltNorm_eq_of_span_eq V (Ideal.span_singleton_mul_left_unit (L.v_unit.map j₁') _)
  have hsub : MvPowerSeries.subst E (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (∏ i, τ i ^ C.α i) h) =
      J' L.v * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ l, τ₁' l ^ C'.α l) h' := by
    rw [← hh, ← hh', ← map_mul, ← L.map_relation]; exact hEs _
  have hradlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (∏ i, τ i ^ C.α i) h))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ^ 2 := by
    rw [hnorm, hjac, hradeq]; exact hd
  obtain ⟨ε', ψ', hψ', hradle, hspan', hEc, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointTransport V n hac _ _ h h' (J' L.v) E hLP.2.2
    hL₁.2.2 hE0 (L.v_unit.map J') hsub ε ψ hψ hradlt
  obtain ⟨hLj', hrad'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S' C' j₁' τ₁' J' ε' ψ' hL₁ hJ' hψ'
  refine ⟨ψ'.toRingHom.comp J', τ₁', hLj', ?_, ?_, ?_, ?_⟩
  · show Ideal.span {ψ' (J' (C'.equation p))} = _
    rw [hh', hspan', ← hh, hspan]
  · have hξJ : Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (∏ i, τ i ^ C.α i) h)} = Ideal.span {j (C.equation p)} := by
      rw [← hh]; exact hspan
    have ht : ∀ i, (ψ'.toRingHom.comp (J'.comp L.Φ)) (C.coord i) - (ψ.toRingHom.comp J) (C.coord i) ∈
        Ideal.span {j (C.equation p)} := by
      intro i
      show ψ' (J' (L.Φ (C.coord i))) - ψ (J (C.coord i)) ∈ _
      have hPt : P (C.coord i) = j₁' (L.Φ (C.coord i)) := rfl
      have hPn : P (C.logCoordOrOne i) = j₁' (L.Φ (C.logCoordOrOne i)) := rfl
      have e : ψ' (J' (L.Φ (C.coord i))) - ψ (J (C.coord i)) =
          j₁' (L.Φ (C.logCoordOrOne i)) * (ψ' (E i) - WittVector.teichmuller p (ε i)) := by
        rw [hEt i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C P J hJ ψ hψ i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
          hPt, hPn]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        ring
      rw [e, ← hξJ]; exact Ideal.mul_mem_left _ _ (hEc i)
    have hs : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j (C.equation p)) ((ψ'.toRingHom.comp (J'.comp L.Φ)) s - (ψ.toRingHom.comp J) s) < 1 := by
      intro s
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ (ψ' (J' (L.Φ s)) - ψ (J s)) < 1
      have hPs : P s = j₁' (L.Φ s) := rfl
      have e : ψ' (J' (L.Φ s)) - ψ (J s) = (ψ' (J' (L.Φ s)) - MvPowerSeries.constantCoeff (J' (L.Φ s))) -
          (ψ (J s) - MvPowerSeries.constantCoeff (J s)) := by
        rw [hJ'.1, hJ.1, hPs]; ring
      rw [e]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_sub_le_max hN hDj _ _).trans_lt (max_lt
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hDj hψ' _).trans_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ'.1))
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hDj hψ _).trans_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1)))
    intro s
    have hag : ψ' (J' (L.Φ s)) - ψ (J s) ∈ Ideal.span {j (C.equation p)} :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.sub_mem_span_of_coords_sub_mem V hN hDj C _ _ ht hs s
    show ψ' (J' (L.Φ s)) - j s ∈ _
    have e : ψ' (J' (L.Φ s)) - j s = (ψ' (J' (L.Φ s)) - ψ (J s)) - (j s - ψ (J s)) := by ring
    rw [e]; exact Ideal.sub_mem _ hag (hcong s)
  · intro s
    show V.v (WittVector.constantCoeff (ψ' (J' s) - j₁' s)) < 1
    rw [WittVector.constantCoeff_apply]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LeadingTeichmuller.valuation_coeff_zero_lt_one_of_untiltNorm_lt_one V hN hD₁
    rw [← hJ'.1 s]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius hN hD₁ hψ' _).trans_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ'.1)
  · have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j₁' (ψ'.toRingHom.comp J') * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁' (C'.equation p)) (j₁' Del) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C P j := by
      rw [hrad', ← hradeq, ← hjac, ← hnorm]; exact hradle
    exact_mod_cast this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftUntilt
