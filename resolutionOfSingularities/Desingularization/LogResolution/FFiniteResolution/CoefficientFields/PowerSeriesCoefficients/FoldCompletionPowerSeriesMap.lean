import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFoldBaseField
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeightedBoundedSeries
open scoped NNReal IntermediateField
open PowerSeries
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldPowerSeriesMap
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoeffBoundedSeries Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RootOfUnityAverage Finset

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_completionRingHom_powerSeries (hΩ : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (hCP : IsCoordPBasis p w S) [IsLocalRing S.ambientSubring] [IsNoetherianRing S.ambientSubring]
    (hprop : ∀ f : S.ambientSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1))
    (hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S.ambientSubring, w (f : Ω) < ε → f ∈ (Ideal.span {x : S.ambientSubring | w (x : Ω) < 1}) ^ k)
    {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω} (hHa : IsHasseDerivationAlong p w S wc wlog DD)
    (s : Ω → Ω) {δ : Ω} (hδ : w δ < 1) (hS : ∀ g ∈ S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (s g)) (hwc : wc ∈ S.ambientSubring)
    (U : Ω) (hUdef : U = if wlog then wc / s wc - 1 else wc - s wc) (hU0 : 0 < w U) (R' : Subring Ω)
    (hR' : ∀ g ∈ S.ambientSubring, s g ∈ R')
    (hinj' : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R', w (f : Ω) < ε → f ∈ (Ideal.span {x : R' | w (x : Ω) < 1}) ^ k) :
    ∃ τ : AdicCompletionMembership.completionSubring w S.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring S x.2) →+* PowerSeries Ω,
      (∀ g, ExchangeSeries.CoeffsIn (adicCompletion w R') (τ g)) ∧
      (∀ (g : AdicCompletionMembership.completionSubring w S.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S x.2)) i, ValuationHasSum w (fun k => DD k (DD i (g : Ω)) * δ ^ k) (coeff i (τ g))) ∧
      (∀ g, ValuationHasSum w (fun i => coeff i (τ g) * U ^ i) (g : Ω)) ∧
      (∀ g : AdicCompletionMembership.completionSubring w S.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S x.2), IsMonomialInCompletion w S.ambientSubring (S.boundary p w) (g : Ω) → Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U) (τ g) 0 (w (g : Ω))) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : AdicCompletionMembership.completionSubring w S.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S x.2), w (g : Ω) < η → ∀ i, w (coeff i (τ g)) * w U ^ i < ε := by
  classical
  have hU1 : w U < 1 := hUdef ▸ NextChart.valuation_fold_sub_lt_one_of_isHasseDerivationAlong S hHa s hδ hS hwc
  have hsw := NextChart.apply_exchangeCoord_eq_add S hHa s hS hwc
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring S x.2
  set H : Subring Ω := AdicCompletionMembership.completionSubring w S.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring S x.2) with hH
  have hH1 : ∀ g ∈ H, w g ≤ 1 := fun g hg => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw hg
  have hhat : ∀ g ∈ S.ambientSubring, g ∈ H := fun g hg => mem_adicCompletion_of_mem _ hg
  have hP : ∀ i, ∀ g ∈ H, DD i g ∈ H := fun i g hg => hHa.2.2.1 i g hg
  obtain ⟨σ₀, hσ, ha, hm, hc⟩ := HigherDerivationExpansion.exists_hasSum_map_add_map_mul_of_higherDerivation hΩ (A := H) (fun i g => DD i g) (fun i g => hH1 _ (hP i g g.2))
    (fun i f g => (hHa.2.1 i _ f.2 _ g.2).1) (fun i f g => (hHa.2.1 i _ f.2 _ g.2).2) hδ
  have hc' : ∀ g : H, w (σ₀ g - g) ≤ w δ := fun g => by
    have := hc g
    rwa [hHa.1 _ g.2] at this
  obtain ⟨σ, hσe⟩ := HigherDerivationExpansion.exists_ringHom_of_map_add_of_map_mul H σ₀ ha hm hδ hc'
  have hσb : ∀ (g : H) {a : ℝ≥0}, w (g : Ω) ≤ a → w (σ g) ≤ max a (w δ) := fun g a h => by
    have e : σ g = (σ₀ g - g) + g := by rw [hσe]; ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hc' g).trans (le_max_right _ _)) (h.trans (le_max_left _ _)))
  have hσ1 : ∀ g : H, w (σ g) ≤ 1 := fun g => (hσb g (hH1 _ g.2)).trans (max_le le_rfl hδ.le)
  have hσs : ∀ g (hg : g ∈ S.ambientSubring), σ ⟨g, hhat g hg⟩ = s g := fun g hg => by
    rw [hσe]; exact valuationHasSum_unique w (hσ ⟨g, hhat g hg⟩) (hS g hg)
  let D : ℕ → H → H := fun i g => ⟨DD i g, hP i g g.2⟩
  have hD0 : ∀ g, D 0 g = g := fun g => Subtype.ext (hHa.1 _ g.2)
  let τ : H →+* PowerSeries Ω :=
    { toFun := fun g => PowerSeries.mk fun i => σ (D i g)
      map_one' := by
        ext i
        rw [coeff_mk, coeff_one]
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; rw [if_pos rfl, hD0, map_one]
        · rw [if_neg h.ne', ← map_zero σ]; exact congrArg σ (Subtype.ext (hasseDerivation_apply_one_eq_zero_of_pos hHa i h))
      map_mul' := fun f g => by
        ext n
        rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [coeff_mk, ← map_mul]
        rw [← map_sum]
        refine congrArg σ (Subtype.ext ?_)
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (hHa.2.1 n _ f.2 _ g.2).2
      map_zero' := by
        ext n
        rw [coeff_mk, map_zero, ← map_zero σ]; exact congrArg σ (Subtype.ext (hasseDerivation_apply_zero hHa n))
      map_add' := fun f g => by
        ext n
        rw [coeff_mk, map_add, coeff_mk, coeff_mk, ← map_add]
        exact congrArg σ (Subtype.ext (hHa.2.1 n _ f.2 _ g.2).1) }
  have hτc : ∀ g i, coeff i (τ g) = σ (D i g) := fun g i => coeff_mk i (fun i => σ (D i g))
  have hb : ∀ g, IsCoeffBounded w (τ g) := fun g i => by rw [hτc]; exact hσ1 _
  have h2 : ∀ (g : H) i, ValuationHasSum w (fun k => DD k (DD i (g : Ω)) * δ ^ k) (coeff i (τ g)) := fun g i => by
    rw [hτc, hσe]; exact hσ (D i g)
  have hle : S.ambientSubring ≤ H := hhat
  have hT0 : ∀ g : S.ambientSubring, HasValueAt w U ((τ.comp (Subring.inclusion hle)) g) g := fun g => by
    obtain ⟨E, hE, hs⟩ := HigherDerivationExpansion.exists_hasSum_hasseTaylorExpansion_of_completion hΩ S hCP hHa s hδ hS hwc U hUdef g g.2
    have : ∀ i, coeff i (τ (Subring.inclusion hle g)) = E i := fun i => valuationHasSum_unique w (h2 _ i) (hE i)
    show ValuationHasSum w (fun i => coeff i (τ (Subring.inclusion hle g)) * U ^ i) g
    simpa only [this] using hs
  obtain ⟨c, hc1, hcc⟩ := exists_lt_one_forall_valuation_le hprop
  obtain ⟨m, z, hz⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal S.ambientSubring))
  have hJ : ∀ f : S.ambientSubring, f ∈ Ideal.span (Set.range z) ↔ w (f : Ω) < 1 := fun f => by
    rw [show Ideal.span (Set.range z) = IsLocalRing.maximalIdeal S.ambientSubring from hz]; exact (hprop f).2
  set ρ := max (max c (w δ)) (w U) with hρ
  have hρ1 : ρ < 1 := max_lt (max_lt hc1 hδ) hU1
  have hzb : ∀ j, IsWeightedBounded w (w U) ρ (τ (Subring.inclusion hle (z j))) := fun j n => by
    rcases n with _ | n
    · rw [pow_zero, mul_one, hτc, hD0]
      exact (hσb _ (hcc _ ((hJ _).1 (Ideal.subset_span ⟨j, rfl⟩)))).trans (le_max_left _ _)
    · rw [pow_succ, ← mul_assoc]
      exact (mul_le_of_le_one_left zero_le (mul_le_one' (hb _ _) (pow_le_one' hU1.le n))).trans (le_max_right _ _)
  have hcont : ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : H, w (g : Ω) < η → IsWeightedStrictlyBounded w (w U) ε (τ g) := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := exists_isWeightedStrictlyBounded_of_valuation_lt S.ambientSubring U hU0 hU1 (τ.comp (Subring.inclusion hle)) (fun g => hb _) hT0 ⟨c, hc1, hcc⟩
      hinj ε hε
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hρ1
    refine ⟨η, hη, fun g hg => ?_⟩
    obtain ⟨r, hr, hl⟩ := g.2
    obtain ⟨N0, hN0⟩ := hl η hη
    obtain ⟨b, hbm, hbe⟩ := HasseTaylorExpansion.exists_sub_eq_sum_monomial_mul_mem_adicCompletion w hΩ S.ambientSubring hw z hJ r hr hl (max N N0)
    have e : g = Subring.inclusion hle (r (max N N0)) +
        ∑ α : Fin (max N N0) → Fin m, (∏ i, Subring.inclusion hle (z (α i))) * (⟨b α, hbm α⟩ : H) := Subtype.ext (by
      push_cast
      simp only [Subring.coe_inclusion]
      rw [← hbe]; ring)
    have h1 : w ((r (max N N0) : S.ambientSubring) : Ω) < η := by
      rw [show ((r (max N N0) : S.ambientSubring) : Ω) = g - (g - r (max N N0)) by ring]
      exact (w.map_sub _ _).trans_lt (max_lt hg (hN0 _ (le_max_right _ _)))
    have hpr : ∀ (n : ℕ) (α : Fin n → Fin m), IsWeightedBounded w (w U) (ρ ^ n) (τ (∏ i, Subring.inclusion hle (z (α i)))) := by
      intro n
      induction n with
      | zero => intro α; rw [pow_zero]; exact isWeightedBounded_one_of_isCoeffBounded hU1 (hb _)
      | succ n ih => intro α; rw [Fin.prod_univ_castSucc, map_mul, pow_succ]; exact IsWeightedBounded.mul hU0 (ih _) (hzb _)
    rw [e, map_add, map_sum]
    refine IsWeightedStrictlyBounded.add (h _ h1) ?_
    refine Finset.sum_induction _ (IsWeightedStrictlyBounded w (w U) ε) (fun _ _ => IsWeightedStrictlyBounded.add) (fun n => by simpa using hε) fun α _ => ?_
    rw [map_mul]
    exact IsWeightedStrictlyBounded.mul hU0 (fun n => (hpr _ α n).trans_lt
      ((pow_le_pow_of_le_one zero_le hρ1.le (le_max_left _ _)).trans_lt hN)) (isWeightedBounded_one_of_isCoeffBounded hU1 (hb _))
  have h3 : ∀ g : H, ValuationHasSum w (fun i => coeff i (τ g) * U ^ i) (g : Ω) := fun g ε hε => by
    obtain ⟨η, hη, h⟩ := hcont ε hε
    obtain ⟨x, hx⟩ := exists_valuation_sub_lt_of_mem_adicCompletion g.2 (min η ε) (lt_min hη hε)
    obtain ⟨N, hN⟩ := hT0 x ε hε
    refine ⟨N, fun M hM => ?_⟩
    have h4 := h (g - Subring.inclusion hle x) (hx.trans_le (min_le_left _ _))
    have e : (g : Ω) - ∑ i ∈ range M, coeff i (τ g) * U ^ i = ((g : Ω) - x) +
        ((x : Ω) - ∑ i ∈ range M, coeff i ((τ.comp (Subring.inclusion hle)) x) * U ^ i) -
        ∑ i ∈ range M, coeff i (τ (g - Subring.inclusion hle x)) * U ^ i := by
      simp only [map_sub, RingHom.comp_apply, sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt (w.map_add_lt (hx.trans_le (min_le_right _ _)) (hN M hM)) ?_)
    exact w.map_sum_lt hε.ne' fun i _ => by rw [map_mul, map_pow]; exact h4 i
  have hσR : ∀ g : H, σ g ∈ adicCompletion w R' := fun g => by
    obtain ⟨r, -, hl⟩ := g.2
    refine AdicExpansion.mem_adicCompletion_of_tendsto w R' hinj' (f := fun n => s (r n)) (fun n => mem_adicCompletion_of_mem _ (hR' _ (r n).2)) fun ε hε => ?_
    obtain ⟨η, hη, h⟩ := hcont ε hε
    obtain ⟨N, hN⟩ := hl η hη
    refine ⟨N, fun n hn => ?_⟩
    have := h (g - Subring.inclusion hle (r n)) (hN n hn) 0
    rw [pow_zero, mul_one, hτc, hD0, map_sub] at this
    rw [← hσs _ (r n).2]; exact this
  refine ⟨τ, fun g i => by rw [hτc]; exact hσR _, h2, h3, fun g hg => ?_, hcont⟩
  obtain ⟨e, heH, he0, heinv, a', hge⟩ := hg
  have he1 : w e = 1 := by
    have h1 : w e * w e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ he0, map_one]
    refine le_antisymm (hH1 _ heH) ?_
    calc (1 : ℝ≥0) = w e * w e⁻¹ := h1.symm
      _ ≤ w e * 1 := mul_le_mul_of_nonneg_left (hH1 _ heinv) zero_le
      _ = w e := mul_one _
  have hTe : Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U) (τ ⟨e, heH⟩) 0 1 := by
    refine isLastDominantIndex_zero_of_coeff hU1 one_pos ?_ (fun k _ => hb _ k)
    rw [hτc, hD0, ← he1, hσe]
    exact w.map_eq_of_sub_lt (by rw [he1]; exact (hc' ⟨e, heH⟩).trans_lt hδ)
  have hbm : ∀ i, S.boundary p w i ∈ S.ambientSubring := fun i => Subalgebra.mem_map.2 ⟨_, (S.x i).2, rfl⟩
  let xH : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → H := fun i => ⟨S.boundary p w i, hhat _ (hbm i)⟩
  have hx0 : ∀ i, ((xH i : H) : Ω) ≠ 0 := fun i h0 => S.chart.2.1.1 i (Subtype.ext h0)
  have hTx : ∀ i, Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w U) (τ (xH i)) 0 (w ((xH i : H) : Ω)) := by
    intro i
    have hvpos : 0 < w (S.boundary p w i) := (Valuation.pos_iff w).2 (hx0 i)
    have hzero : ∀ k, DD k (S.boundary p w i) = 0 → w (coeff k (τ (xH i))) ≤ w (S.boundary p w i) := fun k h => by
      rw [hτc, show D k (xH i) = 0 from Subtype.ext h, map_zero, map_zero]; exact zero_le
    by_cases hwi : S.boundary p w i = wc
    · have hl : wlog = true := by
        rcases hHa.2.2.2.1 with ⟨hl, _⟩ | ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
        · exact hl
        · exact absurd (hwi.trans hk) (StepCompletionInclusions.boundary_ne_param S i k)
        · exact absurd (hwi.trans hk) (StepCompletionInclusions.boundary_ne_residueCoord S i k)
      have hv0 : w (σ (xH i)) = w (S.boundary p w i) := by
        rw [hσs _ (hbm i), hwi, hsw, hl, if_pos rfl]
        refine w.map_eq_of_sub_lt ?_
        rw [add_sub_cancel_left, map_mul]
        exact mul_lt_of_lt_one_right (hwi ▸ hvpos) hδ
      refine isLastDominantIndex_zero_of_coeff hU1 hvpos (by rw [hτc, hD0]; exact hv0) (fun k hk => ?_)
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        have e1 : D 1 (xH i) = xH i := Subtype.ext (by
          show DD 1 (S.boundary p w i) = S.boundary p w i
          rw [hwi, hHa.2.2.2.2.2.1, hl, if_pos rfl])
        rw [hτc, e1, hv0]
      · exact hzero k (by rw [hwi]; exact hHa.2.2.2.2.2.2 k hk2)
    · have hk : ∀ k, 1 ≤ k → DD k (S.boundary p w i) = 0 := fun k hk => hHa.2.2.2.2.1 k hk _ hwi (Or.inl ⟨i, rfl⟩)
      refine isLastDominantIndex_zero_of_coeff hU1 hvpos ?_ (fun k h => hzero k (hk k h))
      rw [hτc, hD0, hσs _ (hbm i), eq_sum_range_of_valuationHasSum 1 (fun k h => by rw [hk k h, zero_mul]) (hS _ (hbm i)),
        Finset.sum_range_one, pow_zero, mul_one, hHa.1 _ (hhat _ (hbm i))]
  exact isLastDominantIndex_zero_of_monomial τ hb hU0 hU1 g ⟨e, heH⟩ xH a' hx0 hge he1 hTe hTx

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldPowerSeriesMap

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldPowerSeriesMap
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart
variable (p : ℕ) [Fact p.Prime]

theorem foldChartRefinement_small_mem_pow_span_ltOne : ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.StepHypotheses σ j a rc → rc.fold = true → ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
    ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S1p.ambientSubring, w (f : Ω) < ε → f ∈ (Ideal.span {x : S1p.ambientSubring | w (x : Ω) < 1}) ^ k := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH _ S1p _
  have hv := HigherDerivationExpansion.isRankOneFunctionFieldValuation_foldBaseField σ j a rc hH.2.2.1.1
  have hff : ThickLocalUniformization.IsFFinite rc.κ1 p := hH.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hprop, h0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ rc.κ1 rc.l1 hff hv
    (ChartRefinement.MonomialTaylorExpansion.isThick_foldBaseField hΩ hK σ j a rc hH.2.2.1.1) S1p (chartCoordsArePBasis p Ω w rc.κ1 rc.l1 hff hv S1p)
  exact RootOfUnityAverage.exists_pos_mem_span_valuation_lt_one_pow hprop h0

theorem exists_completionRingHom_powerSeries_of_folded : ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.StepHypotheses σ j a rc → Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc), Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.IsNextChart σ.toUniformizationState rc ch → rc.fold = true →
    ∀ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p →
    ∃ τ : AdicCompletionMembership.completionSubring w S1p.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p x.2) →+* PowerSeries Ω,
      (∀ g, ExchangeSeries.CoeffsIn (adicCompletion w ch.ambientSubring) (τ g)) ∧
      (∀ (g : AdicCompletionMembership.completionSubring w S1p.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p x.2)) i, ValuationHasSum w (fun k => rc.DD1 k (rc.DD1 i (g : Ω)) * rc.δ1 ^ k) (PowerSeries.coeff i (τ g))) ∧
      (∀ g, ValuationHasSum w (fun i => PowerSeries.coeff i (τ g) * Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord σ.toUniformizationState rc ^ i) (g : Ω)) ∧
      (∀ g : AdicCompletionMembership.completionSubring w S1p.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p x.2), IsMonomialInCompletion w S1p.ambientSubring (S1p.boundary p w) (g : Ω) →
        Desingularization.LogResolution.GoodCharts.IsLastDominantIndex w (w (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord σ.toUniformizationState rc)) (τ g) 0 (w (g : Ω))) ∧
      ∀ ε : ℝ≥0, 0 < ε → ∃ η : ℝ≥0, 0 < η ∧ ∀ g : AdicCompletionMembership.completionSubring w S1p.ambientSubring (fun x => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p x.2), w (g : Ω) < η →
        ∀ i, w (PowerSeries.coeff i (τ g)) * w (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord σ.toUniformizationState rc) ^ i < ε := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh hf S1p hS1p
  have hv := HigherDerivationExpansion.isRankOneFunctionFieldValuation_foldBaseField σ j a rc hH.2.2.1.1
  have hff : ThickLocalUniformization.IsFFinite rc.κ1 p := hH.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCP := chartCoordsArePBasis p Ω w rc.κ1 rc.l1 hff hv S1p
  obtain ⟨_, _, hprop, h0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ rc.κ1 rc.l1 hff hv
    (ChartRefinement.MonomialTaylorExpansion.isThick_foldBaseField hΩ hK σ j a rc hH.2.2.1.1) S1p hCP
  obtain ⟨_, _, _, _, _, hfk⟩ := exists_ringEquiv_nextGround_close σ j a rc hH.2.2 (nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2)
  obtain ⟨_, _, hprop', h0'⟩ := chartRingLocalNoetherianAdicFiner p Ω w hΩ _ _ hfk hF.1 hF.2.1 ch
    (chartCoordsArePBasis p Ω w _ _ hfk hF.1 ch)
  have hU0 : 0 < w (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord σ.toUniformizationState rc) := by
    have htr := hF.2.2.2.2.2.2.2.2.2.2.2
    rw [pos_iff_ne_zero]
    intro h0
    rw [Valuation.zero_iff] at h0
    rw [h0] at htr
    exact htr isAlgebraic_zero
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -,
    hfd⟩ := hH.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, -, -, -, hw1, hHa, -, -, -, hsig, -, -, -, hδ, -⟩ := hfd hf
  obtain rfl : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  exact exists_completionRingHom_powerSeries hΩ S1p' hCP hprop (RootOfUnityAverage.exists_pos_mem_span_valuation_lt_one_pow hprop h0) hHa rc.sig1 hδ hsig hw1 _ (by rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord, if_pos hf]) hU0
    ch.ambientSubring (fun g hg => (hCh.2 hf S1p' hS1p).1 ⟨g, hg, rfl⟩) (RootOfUnityAverage.exists_pos_mem_span_valuation_lt_one_pow hprop' h0')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldPowerSeriesMap
