import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.DenominatorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.CoefficientValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.NormsOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.WindowDenominators
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.window_denominators_of_ball_move (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMovesWithCentre.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForGenerators.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowDenominators.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht r gen
  obtain ⟨s0, num, numx, β, w, d, hnum, hnumx, hs0w, hβ, hw, hd⟩ :=
    h2 sB Bs s X ρ hO hMC hE D O Vp hAC hF1 j₁ τ₁ hL hD r gen
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hmonoQ : ∀ jQ : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jQ (D.chart.C.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ jQ →
      (∀ l ∈ D.chart.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ (D.chart.C.coord l)) = Vp.v (τ₁ l)) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ (D.baseLift.L.Φ s0)) = Vp.v (∏ l, τ₁ l ^ β l) := by
    intro jQ hQd hSC hml
    have hQ := hN _ hQd
    have hunit : ∀ y : D.chart.S, Vp.v ((j₁ y).coeff 0) = 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ y) = 1 := by
      intro y hy
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials.untiltNorm_eq_one_iff hN hQd]
      have e : (jQ y).coeff 0 = (j₁ y).coeff 0 + WittVector.constantCoeff (jQ y - j₁ y) := by
        rw [map_sub]
        show (jQ y).coeff 0 = (j₁ y).coeff 0 + ((jQ y).coeff 0 - (j₁ y).coeff 0)
        ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact hSC y), hy]
    have hw1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ w) = 1 := hunit w hw
    have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ d) = 1 := hunit d hd
    have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ (D.baseLift.L.Φ s0)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ d * jQ (D.baseLift.L.Φ s0)) := by
      show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.normMonoidHom Vp _ hQd _
      rw [map_mul]
      show _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ (jQ d) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ _
      rw [hd1, one_mul]
    rw [e1, hQ.2.2.2.2.2.2.1 _ ((∏ l, jQ (D.chart.C.coord l) ^ β l) * jQ w)
      (by simpa only [map_sub, map_mul, map_prod, map_pow] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.map_mem_span_singleton jQ hs0w)]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.normMonoidHom Vp _ hQd _ = _
    rw [map_mul, map_prod]
    show (∏ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ (jQ (D.chart.C.coord l) ^ β l)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ (jQ w) = _
    rw [hw1, mul_one, map_prod]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [map_pow]
    by_cases hl : l ∈ D.chart.C.xs
    · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.normMonoidHom Vp _ hQd _ = _
      rw [map_pow]
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ _ ^ β l = _
      rw [hml l hl]
    · rw [hβ l hl, pow_zero, pow_zero]
      exact hQ.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  have hSC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₁ := fun s => by simp
  have hP := hmonoQ j₁ hD hSC1 (fun l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.norm_coordinate_of_isLift Vp hL hD l hl)
  have hball : ∀ (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      ∃ jQ : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jQ (D.chart.C.equation p)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ jQ ∧
        (∀ l ∈ D.chart.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ (D.chart.C.coord l)) = Vp.v (τ₁ l)) ∧
        ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)) (ψ (ιB y)) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jQ (D.chart.C.equation p)) (jQ (D.baseLift.L.Φ y)) := by
    intro ε ψ hψ
    obtain ⟨jQ, hQ, hOM, hSC, hsp, hrd⟩ :=
      h1 sB Bs s X ρ hO hMC hE D O Vp hAC hF1 j₁ τ₁ hL hD τB ρ₀ ιB h hLB hπB hρ hFF hcc ht ε ψ hψ
    obtain ⟨-, -, -, hm⟩ := hE O Vp hAC hF1 D.chart D.colors D.exponents D.chart_isStrict D.chart D.colors D.exponents D.chart_isStrict j₁ jQ ⟨⟨τ₁, hL⟩, hD⟩ hQ hOM
    refine ⟨jQ, hQ.2, hSC, fun l hl => ?_, fun y => ?_⟩
    · rw [← hm D.chart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.isStrict_of_isStrictL D.chart_isStrict) j₁ jQ ⟨⟨τ₁, hL⟩, hD⟩ hQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.imagePoint_id_self _ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.imagePoint_id_self _ _) hSC l hl]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.norm_coordinate_of_isLift Vp hL hD l hl
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.norm_eq_of_span_eq Vp hsp]
      exact ((hN _ hQ.2).2.2.2.2.2.2.1 _ _ (hrd y)).symm
  have ha0 : Vp.v (∏ l, τ₁ l ^ β l) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 (fun l _ => ?_)
    rw [map_pow]
    by_cases hl : l ∈ D.chart.C.xs
    · refine pow_ne_zero _ (fun h0 => hL.2.1 (Vp.eq_zero _ ?_))
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [map_pow, h0, zero_pow]
      exact Nat.one_le_iff_ne_zero.1 (D.chart.C.α_pos l hl)
    · rw [hβ l hl, pow_zero]; exact one_ne_zero
  refine ⟨s0, ∏ l, τ₁ l ^ β l, num, numx, ?_, fun h0 => ha0 (by rw [h0, map_zero]), ?_, hnum, ?_, ?_⟩
  · intro hs
    have h0 := (hN _ hD).2.2.2.2.1 (j₁ (D.baseLift.L.Φ s0))
    rw [hP] at h0
    exact ha0 (h0.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.map_mem_span_singleton j₁ hs))
  · intro ε ψ hψ
    obtain ⟨jQ, hQd, hSC, hml, hrd⟩ := hball ε ψ hψ
    rw [hrd]
    exact hmonoQ jQ hQd hSC hml
  · intro i ε ψ hψ
    obtain ⟨jQ, hQd, hSC, hml, hrd⟩ := hball ε ψ hψ
    have hQ := hN _ hQd
    rw [hrd, ← hQ.2.2.2.2.2.2.1 (jQ (gen i) * jQ (D.baseLift.L.Φ s0)) (jQ (D.baseLift.L.Φ (num i)))
      (by simpa only [map_sub, map_mul] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.map_mem_span_singleton jQ (hnum i)), hQ.2.1, hmonoQ jQ hQd hSC hml]
    exact mul_le_of_le_one_left zero_le (hQ.2.2.2.2.2.1 _)
  · intro i hi
    refine ⟨hnumx i hi, fun ε ψ hψ => ?_⟩
    obtain ⟨jQ, hQd, hSC, hml, hrd⟩ := hball ε ψ hψ
    have hQ := hN _ hQd
    rw [hrd, ← hQ.2.2.2.2.2.2.1 (jQ (D.chart.C.coord i) * jQ (D.baseLift.L.Φ s0)) (jQ (D.baseLift.L.Φ (numx i)))
      (by simpa only [map_sub, map_mul] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.map_mem_span_singleton jQ (hnumx i hi)), hQ.2.1, hmonoQ jQ hQd hSC hml, hml i hi]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.denominators_at_generators_of_one (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForElement.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForGenerators.{u} p := by
  intro sB Bs s X ρ hO hMC hE D O _ _ _ Vp hAC hF j₁ τ₁ hL hD r gen
  classical
  have hg := hG sB Bs s X ρ hO hMC hE D O Vp hAC hF j₁ τ₁ hL hD
  obtain ⟨s0, num, β, w, d, hnum, hmono, hβ, hw, hdu⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.exists_common_denominator (Ideal.span {D.chart.C.equation p}) D.baseLift.L.Φ (fun x => Vp.v ((j₁ x).coeff 0) = 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_one Vp j₁)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_mul_eq_one Vp j₁) (fun x => Vp.v ((j₁ x).coeff 0) = 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_one Vp j₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonDenominators.coeff_valuation_mul_eq_one Vp j₁)
      D.chart.C.xs D.chart.C.coord (Sum.elim gen D.chart.C.coord) (fun i => hg (Sum.elim gen D.chart.C.coord i))
  exact ⟨s0, fun i => num (Sum.inl i), fun l => num (Sum.inr l), fun l => ∑ i, β i l, w, d,
    fun i => hnum (Sum.inl i), fun l _ => hnum (Sum.inr l), hmono, hβ, hw, hdu⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.WindowDenominators
