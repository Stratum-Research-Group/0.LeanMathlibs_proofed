import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeightedBoundedSeries
open scoped NNReal
open PowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries

variable {p : ℕ} [Fact p.Prime]

theorem existsContinuousTaylorMapWithoutTopIndex : ExistsContinuousTaylorMapWithoutTopIndex.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh
  classical
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hX : HassePreservingTwistNearId p w σ rc := hH.2.2.2
  have hTay := taylorExpansionHasse_of_stepHypotheses Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  have hr0 : 0 < w (nextCoord σ.toUniformizationState rc) := ExchangeSeries.valuation_nextCoord_pos σ.toUniformizationState rc hF
  have hU1 : w (nextCoord σ.toUniformizationState rc) < 1 := by
    rw [ExchangeSeries.valuation_nextCoord_eq_exchangeIncrement σ j a rc hC]; exact valuation_exchangeIncrement_lt_one σ j a rc hC
  have hHa : IsHasseDerivationAlong p w rc.Sp (rc.wc : Ω) rc.wlog rc.DDw := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hC
    exact h
  have hm : ∀ x : rc.Sp.ambientSubring, (x : Ω) ∈ adicCompletion w rc.Sp.ambientSubring :=
    fun x => AdicCompletionMembership.mem_adicCompletion_of_mem w rc.Sp.ambientSubring x.2
  let e : rc.Sp.ambientSubring → ℕ → rc.Sp.ambientSubring := fun g i => ⟨rc.DDw i g, hX.1 i g g.2⟩
  let φ₀ : rc.Sp.ambientSubring → PowerSeries Ω := fun g => mk fun i => rc.sig (e g i)
  have hmul : ∀ f g, φ₀ (f * g) = φ₀ f * φ₀ g := fun f g => by
    ext i
    have : e (f * g) i = ∑ l ∈ Finset.range (i + 1), e f l * e g (i - l) := Subtype.ext (by
      push_cast; exact (hHa.2.1 i f (hm f) g (hm g)).2)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [φ₀, coeff_mk, this, map_sum, map_mul]
  have he0 : ∀ g, e g 0 = g := fun g => Subtype.ext (hHa.1 g (hm g))
  have hone : φ₀ 1 = 1 := by
    have h1 : φ₀ 1 ≠ 0 := fun h => by
      have := congrArg (coeff 0) h
      simp only [φ₀, coeff_mk, he0, map_one, map_zero] at this
      exact one_ne_zero this
    have h2 := hmul 1 1
    rw [mul_one] at h2
    exact mul_left_cancel₀ h1 (by rw [← h2, mul_one])
  let φ : rc.Sp.ambientSubring →+* PowerSeries Ω :=
    RingHom.mk' { toFun := φ₀, map_one' := hone, map_mul' := hmul } fun f g => by
      ext i
      have : e (f + g) i = e f i + e g i := Subtype.ext (hHa.2.1 i f (hm f) g (hm g)).1
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, φ₀, coeff_mk, this, map_add]
  have hφc : ∀ g i, coeff i (φ g) = rc.sig (e g i) := fun g i => by
    show coeff i (φ₀ g) = _
    simp only [φ₀, coeff_mk]
  have hφm : ∀ g i, coeff i (φ g) ∈ ch.ambientSubring := fun g i => by
    rw [hφc]; exact hCh.1 ⟨_, rfl⟩
  have hb : ∀ g, IsCoeffBounded w (φ g) := fun g i => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring ch (hφm g i)
  have hT : ∀ g : rc.Sp.ambientSubring, HasValueAt w (nextCoord σ.toUniformizationState rc) (φ g) g := fun g => by
    obtain ⟨e', he', hs⟩ := hTay g
    have : ∀ i, e' i = e g i := fun i => Subtype.ext (he' i)
    unfold HasValueAt
    simpa only [hφc, this] using hs
  obtain ⟨_, _, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ σ.κ σ.l σ.ffin σ.vff σ.thick rc.Sp
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff rc.Sp)
  obtain ⟨_, _, hprop', hinj0'⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ (groundImage σ.toUniformizationState rc)
    (imageAdjoinField σ.toUniformizationState rc) (isFFinite_groundImage σ.toUniformizationState rc) hF.1 hF.2.1 ch
    (chartCoordsArePBasis p Ω w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc)
      (isFFinite_groundImage σ.toUniformizationState rc) hF.1 ch)
  obtain ⟨τ, hL, hag, hTτ, hcτ⟩ :=
    exists_extend_completionSubring hΩ rc.Sp.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring rc.Sp x.2) _ hr0 hU1 φ hb hT
      (exists_isWeightedStrictlyBounded_of_valuation_lt _ _ hr0 hU1 φ hb hT (exists_lt_one_forall_valuation_le hprop) (exists_pos_mem_span_valuation_lt_one_pow hprop hinj0))
  refine ⟨τ, fun g i => ?_, fun g e' he' => ?_, hTτ, hcτ⟩
  · have hp : ∀ N : ℕ, 0 < (1 / 2 : ℝ≥0) ^ N * w (nextCoord σ.toUniformizationState rc) ^ i := fun N =>
      mul_pos (pow_pos (by norm_num) N) (pow_pos hr0 i)
    choose x _ hx using fun N : ℕ => hL g _ (hp N)
    refine AdicExpansion.mem_adicCompletion_of_tendsto w ch.ambientSubring (exists_pos_mem_span_valuation_lt_one_pow hprop' hinj0')
      (f := fun N => coeff i (φ (x N)))
      (fun N => AdicCompletionMembership.mem_adicCompletion_of_mem w ch.ambientSubring (hφm _ i)) fun ε hε => ?_
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ≥0) < 1 by norm_num)
    refine ⟨N, fun M hM => ?_⟩
    have := hx M i
    rw [map_sub] at this
    exact ((lt_of_mul_lt_mul_right this zero_le).trans_le
      (pow_le_pow_of_le_one zero_le (by norm_num) hM)).trans hN
  · have h0 : (e' 0 : Ω) = g := (he' 0).trans (hHa.1 g g.2)
    rw [hag g (e' 0) h0]
    ext i
    rw [hφc, coeff_mk]
    exact congrArg rc.sig (Subtype.ext (by show rc.DDw i (e' 0 : Ω) = e' i; rw [h0, he' i]))

theorem existsExchangeSeriesFactorization : ExchangeSeries.ExistsExchangeSeriesFactorization.{u} p :=
  existsExchangeSeriesFactorization_of_withoutDominantIndex existsContinuousTaylorMapWithoutTopIndex monomialFactorMemCompletion

theorem reexpansionIndexEqDominantIndex : DominantIndex.ReexpansionIndexEqDominantIndex.{u} p := ExchangeSeries.reexpansionIndexEqDominantIndex_of_exchangeSeries existsExchangeSeriesFactorization

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage
