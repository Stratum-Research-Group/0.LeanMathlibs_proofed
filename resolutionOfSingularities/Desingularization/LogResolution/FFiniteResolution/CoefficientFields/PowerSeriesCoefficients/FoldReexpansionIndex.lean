import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldCompletionPowerSeriesMap
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldReexpansionIndexReduction
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ReexpansionStrassmannIndex
open scoped NNReal
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation

variable {p : ℕ} [Fact p.Prime]

theorem foldReexpansionIndex : FoldReexpansionIndex.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh hf S1p hS1p Ψζ hΨ hs ψ0 uu K Pk h1 h2 h3 h4 h5 h6
    h7 h9 h10 h11 hg
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := FoldPowerSeriesMap.exists_completionRingHom_powerSeries_of_folded p Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh hf S1p hS1p
  have hinj := FoldPowerSeriesMap.foldChartRefinement_small_mem_pow_span_ltOne p Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf S1p hS1p
  obtain ⟨_, _, _, _, _, hfk⟩ := exists_ringEquiv_nextGround_close σ j a rc hH.2.2 (nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2)
  obtain ⟨_, _, hprop', h0'⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ _ _ hfk hF.1 hF.2.1 ch
    (chartCoordsArePBasis p Ω w _ _ hfk hF.1 ch)
  have hU1 := valuation_nextCoord_lt_one σ j a rc hH.2.2
  have hU0 : 0 < w (nextCoord σ.toUniformizationState rc) := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    rw [pos_iff_ne_zero]
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -,
    hfd⟩ := hH.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, ha1, hza, -, -, hHa, hh, hhm, hh1, -, -, -, hSa, hδ, -⟩ := hfd hf
  obtain rfl : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  have hw : ∀ x : S1p'.ambientSubring, w (x : Ω) ≤ 1 := fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p' x.2
  have hchw : ∀ x : ch.ambientSubring, w (x : Ω) ≤ 1 := fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring ch x.2
  set U := nextCoord σ.toUniformizationState rc
  let aH : AdicCompletionMembership.completionSubring w S1p'.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p' x.2) := ⟨rc.a1, AdicCompletionMembership.mem_adicCompletion_of_mem w _ ha1⟩
  have hb : CoeffBoundedSeries.IsCoeffBounded w (τ aH) := CoeffBoundedSeries.isCoeffBounded_of_coeffsIn w ch.ambientSubring hchw (t1 aH)
  have c0 : PowerSeries.coeff 0 (τ aH) = rc.ζ ^ p ^ rc.j1 := by
    have := t2 aH 0
    rw [show rc.DD1 0 (aH : Ω) = rc.a1 from hHa.1 _ aH.2] at this
    exact valuationHasSum_unique w this hSa
  have c1 : w (PowerSeries.coeff 1 (τ aH)) = 1 := by
    have := t2 aH 1
    rw [show rc.DD1 1 (aH : Ω) = rc.h1 from hh.symm] at this
    have hhH := AdicCompletionMembership.mem_adicCompletion_of_mem w _ hhm
    have h2 := AdicExpansion.valuation_sub_partialSum_le w this 1 (B := w rc.δ1) fun m hm => by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left zero_le (AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w _ hw (hHa.2.2.1 m _ hhH))).trans
        (pow_le_of_le_one zero_le hδ.le (by omega))
    rw [Finset.sum_range_one, pow_zero, mul_one, hHa.1 _ hhH] at h2
    rw [← hh1]
    exact w.map_eq_of_sub_lt (by rw [hh1]; exact h2.trans_lt hδ)
  have hbig : ∀ i, 1 < i → w (PowerSeries.coeff i (τ aH)) * w U ^ i ≤ w U ^ 2 := fun i hi =>
    (mul_le_of_le_one_left zero_le (hb i)).trans (pow_le_pow_of_le_one zero_le hU1.le hi)
  have hsq : w U ^ 2 < w U := by rw [pow_two]; exact mul_lt_of_lt_one_right hU0 hU1
  have hval : w (rc.ζ ^ p ^ rc.j1 - rc.a1) = w U := by
    have h2 := AdicExpansion.valuation_sub_partialSum_le w (t3 aH) 2 (B := w U ^ 2) fun m hm => by rw [map_mul, map_pow]; exact hbig m hm
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, c0] at h2
    have h3 : w (PowerSeries.coeff 1 (τ aH) * U) = w U := by rw [map_mul, c1, one_mul]
    rw [Valuation.map_sub_swap, ← h3]
    refine w.map_eq_of_sub_lt ?_
    rw [h3, sub_sub]
    exact h2.trans_lt hsq
  have hco : ∀ i, 1 ≤ i → w (PowerSeries.coeff i (PowerSeries.C (rc.ζ ^ p ^ rc.j1) - τ aH)) =
      w (PowerSeries.coeff i (τ aH)) := fun i hi => by
    rw [map_sub, PowerSeries.coeff_C, if_neg (by omega), zero_sub, Valuation.map_neg]
  have hGt : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U) (PowerSeries.C (rc.ζ ^ p ^ rc.j1) - τ aH) 1 (w (rc.ζ ^ p ^ rc.j1 - rc.a1)) := by
    rw [hval]
    refine ⟨by rw [hco 1 le_rfl, c1, one_mul, pow_one], fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i 2 with h | h
      · interval_cases i
        · rw [map_sub, PowerSeries.coeff_C, if_pos rfl, c0, sub_self, map_zero, zero_mul]; exact zero_le
        · rw [hco 1 le_rfl, c1, one_mul, pow_one]
      · rw [hco i (by omega)]; exact ((hbig i h).trans_lt hsq).le
    · rw [hco i hi.le]; exact (hbig i hi).trans_lt hsq
  exact StrassmannIndex.exists_reexpansion_isStrassmannIndex p w hΩ S1p'.ambientSubring ch.ambientSubring _ hchw (fun y hy => ExchangeNextChart.inv_mem_ambientSubring S1p' y.2 hy) hinj
    (RootOfUnityAverage.exists_pos_mem_span_valuation_lt_one_pow hprop' h0') (S1p'.boundary p w) τ U rc.ζ rc.a1 ψ rc.j1 hU0 hU1 (hCh.2 hf S1p' hS1p).2.1 ha1 hψ t1 t3 t5 t4
    hGt hza Ψζ hΨ hs ψ0 uu K Pk h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 hg

theorem reexpansionReductionOrderOfLink_true : ReexpansionReductionOrderOfLink.{u} p true := reexpansionReductionOrderOfLink_true_of_foldReexpansionIndex foldReexpansionIndex

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
