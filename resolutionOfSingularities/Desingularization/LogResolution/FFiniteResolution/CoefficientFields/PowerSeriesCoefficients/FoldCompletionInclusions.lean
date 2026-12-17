import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseTaylorExpansionOfFold
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HigherDerivationRingHom
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
open scoped NNReal IntermediateField
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HigherDerivationExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Finset

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_hasSum_hasseTaylorExpansion_of_completion (hΩ : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (hCP : IsCoordPBasis p w S) {wc : Ω} {wlog : Bool} {DD : ℕ → Ω → Ω} (hHa : IsHasseDerivationAlong p w S wc wlog DD)
    (s : Ω → Ω) {δ : Ω} (hδ : w δ < 1) (hS : ∀ g ∈ S.ambientSubring, ValuationHasSum w (fun i => DD i g * δ ^ i) (s g)) (hwc : wc ∈ S.ambientSubring)
    (U : Ω) (hUdef : U = if wlog then wc / s wc - 1 else wc - s wc) :
    ∀ g ∈ S.ambientSubring, ∃ E : ℕ → Ω, (∀ i, ValuationHasSum w (fun k => DD k (DD i g) * δ ^ k) (E i)) ∧
      ValuationHasSum w (fun i => E i * U ^ i) g := by
  have hU1 : w U < 1 := hUdef ▸ NextChart.valuation_fold_sub_lt_one_of_isHasseDerivationAlong S hHa s hδ hS hwc
  have hsw := NextChart.apply_exchangeCoord_eq_add S hHa s hS hwc
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => valuation_le_one_of_mem_ambientSubring S x.2
  let H : Subring Ω := AdicCompletionMembership.completionSubring w S.ambientSubring hw
  have hH1 : ∀ g ∈ H, w g ≤ 1 := fun g hg => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw hg
  have hhat : ∀ g ∈ S.ambientSubring, g ∈ H := fun g hg => mem_adicCompletion_of_mem _ hg
  have hP : ∀ i, ∀ g ∈ H, DD i g ∈ H := fun i g hg => hHa.2.2.1 i g hg
  obtain ⟨σ₀, hσ, ha, hm, hc⟩ := exists_hasSum_map_add_map_mul_of_higherDerivation hΩ (A := H) (fun i g => DD i g) (fun i g => hH1 _ (hP i g g.2))
    (fun i f g => (hHa.2.1 i _ f.2 _ g.2).1) (fun i f g => (hHa.2.1 i _ f.2 _ g.2).2) hδ
  have hc' : ∀ g : H, w (σ₀ g - g) ≤ w δ := fun g => by
    have := hc g
    rwa [hHa.1 _ g.2] at this
  obtain ⟨σ, hσe⟩ := exists_ringHom_of_map_add_of_map_mul H σ₀ ha hm hδ hc'
  have hσ1 : ∀ g : H, w (σ g) ≤ 1 := fun g => by
    have e : σ g = (σ₀ g - g) + g := by rw [hσe]; ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hc' g).trans hδ.le) (hH1 _ g.2))
  have hσs : ∀ g (hg : g ∈ S.ambientSubring), σ ⟨g, hhat g hg⟩ = s g := fun g hg => by
    rw [hσe]; exact valuationHasSum_unique w (hσ ⟨g, hhat g hg⟩) (hS g hg)
  let D' : ℕ → S.ambientSubring → Ω := fun i g => σ ⟨DD i g, hP i g (hhat g g.2)⟩
  obtain ⟨τ, hτ, ha', hm', hc2⟩ := exists_hasSum_map_add_map_mul_of_higherDerivation hΩ (A := S.ambientSubring) D' (fun i g => hσ1 _)
    (fun i f g => by
      simp only [D']
      rw [← map_add]
      exact congrArg σ (Subtype.ext (hHa.2.1 i _ (hhat _ f.2) _ (hhat _ g.2)).1))
    (fun j f g => by
      simp only [D', ← map_mul]
      rw [← map_sum]
      refine congrArg σ (Subtype.ext ?_)
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (hHa.2.1 j _ (hhat _ f.2) _ (hhat _ g.2)).2) hU1
  have hD0 : ∀ g : S.ambientSubring, D' 0 g = σ ⟨g, hhat g g.2⟩ := fun g =>
    congrArg σ (Subtype.ext (hHa.1 _ (hhat _ g.2)))
  have hr1 : max (w δ) (w U) < 1 := max_lt hδ hU1
  have hsub : ∀ g : S.ambientSubring, w (τ g - g) ≤ max (w δ) (w U) := by
    intro g
    have e : τ g - g = (τ g - D' 0 g) + (σ₀ ⟨g, hhat g g.2⟩ - g) := by rw [hD0, hσe]; ring
    rw [e]
    exact (w.map_add _ _).trans ((max_le_max (hc2 g) (hc' ⟨g, hhat g g.2⟩)).trans_eq (max_comm _ _))
  obtain ⟨T, hT⟩ := exists_ringHom_of_map_add_of_map_mul S.ambientSubring τ ha' hm' hr1 hsub
  have hcoord : ∀ k, S.absoluteCoords p w k ∈ S.ambientSubring ∧ ((∃ i, S.absoluteCoords p w k = S.boundary p w i) ∨
      (∃ i, S.absoluteCoords p w k = ((S.y i : S.S) : Ω)) ∨ (∃ i, S.absoluteCoords p w k = ((S.W i : S.S) : Ω))) := by
    intro k
    unfold CoordinateChart.absoluteCoords
    refine Fin.addCases (fun k1 => ?_) (fun k2 => ?_) k
    · rw [Fin.append_left]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k1
      · rw [Fin.append_left]; exact ⟨Subalgebra.mem_map.2 ⟨_, (S.x i).2, rfl⟩, Or.inl ⟨i, rfl⟩⟩
      · rw [Fin.append_right]; exact ⟨Subalgebra.mem_map.2 ⟨_, (S.y i).2, rfl⟩, Or.inr (Or.inl ⟨i, rfl⟩)⟩
    · rw [Fin.append_right]; exact ⟨Subalgebra.mem_map.2 ⟨_, (S.W k2).2, rfl⟩, Or.inr (Or.inr ⟨k2, rfl⟩)⟩
  have hz : ∀ i (g : S.ambientSubring), DD i g = 0 → D' i g * U ^ i = 0 := fun i g h => by
    have : D' i g = σ 0 := congrArg σ (Subtype.ext h)
    rw [this, map_zero, zero_mul]
  have hfix : ∀ k, T ⟨S.absoluteCoords p w k, (hcoord k).1⟩ = S.absoluteCoords p w k := by
    intro k
    rw [hT]
    by_cases ht : S.absoluteCoords p w k = wc
    · have e : (⟨S.absoluteCoords p w k, (hcoord k).1⟩ : S.ambientSubring) = ⟨wc, hwc⟩ := Subtype.ext ht
      rw [e, ht]
      have h2 := eq_sum_range_of_valuationHasSum 2 (fun i hi => hz i ⟨wc, hwc⟩ (hHa.2.2.2.2.2.2 i hi)) (hτ ⟨wc, hwc⟩)
      rw [h2, Finset.sum_range_succ, Finset.sum_range_one, hD0, pow_zero, mul_one, pow_one, hσs wc hwc, hUdef]
      cases hl : wlog
      · have e1 : D' 1 ⟨wc, hwc⟩ = σ 1 := congrArg σ (Subtype.ext (by
          show DD 1 wc = 1
          rw [hHa.2.2.2.2.2.1, hl]; rfl))
        rw [e1, map_one]
        simp only [Bool.false_eq_true, if_false]
        ring
      · have e1 : D' 1 ⟨wc, hwc⟩ = σ ⟨wc, hhat wc hwc⟩ := congrArg σ (Subtype.ext (by
          show DD 1 wc = wc
          rw [hHa.2.2.2.2.2.1, hl]; rfl))
        rw [e1, hσs wc hwc]
        simp only [if_true]
        have hw0 : wc ≠ 0 := by
          rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf, _⟩
          · rw [hi]; exact fun h => S.chart.2.1.1 i (Subtype.ext h)
          · rw [hl] at hf; exact absurd hf (by decide)
        have hs0 : s wc ≠ 0 := by
          rw [hsw, hl, if_pos rfl]
          have h1 : w (1 + δ) = 1 := by
            rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
          have h10 : (1 + δ) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
          rw [show wc + wc * δ = wc * (1 + δ) by ring]
          exact mul_ne_zero hw0 h10
        field_simp
        ring
    · have hkill : ∀ i, 1 ≤ i → DD i (S.absoluteCoords p w k) = 0 := fun i hi => hHa.2.2.2.2.1 i hi _ ht (hcoord k).2
      have h1 := eq_sum_range_of_valuationHasSum 1 (fun i hi => hz i ⟨_, (hcoord k).1⟩ (hkill i hi)) (hτ ⟨_, (hcoord k).1⟩)
      have h1' := eq_sum_range_of_valuationHasSum 1 (fun i hi => by
        show DD i (S.absoluteCoords p w k) * δ ^ i = 0
        rw [hkill i hi, zero_mul]) (hS _ (hcoord k).1)
      rw [h1, Finset.sum_range_one, pow_zero, mul_one, hD0, hσs _ (hcoord k).1, h1', Finset.sum_range_one, pow_zero,
        mul_one, hHa.1 _ (hhat _ (hcoord k).1)]
  have hfin := apply_eq_self_of_pSpansWithin (p := p) S.ambientSubring (fun g hg => valuation_le_one_of_mem_ambientSubring S hg) (S.absoluteCoords p w) (fun k => (hcoord k).1) hCP.1 T hfix
    hr1 (fun g => by rw [hT]; exact hsub g)
  intro g hg
  refine ⟨fun i => D' i ⟨g, hg⟩, fun i => ?_, ?_⟩
  · have := hσ ⟨DD i g, hP i g (hhat g hg)⟩
    rw [← hσe] at this
    exact this
  · have := hτ ⟨g, hg⟩
    rw [← hT, hfin] at this
    exact this

variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isRankOneFunctionFieldValuation_foldBaseField (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) : Desingularization.IsRankOneFunctionFieldValuation rc.κ1 (Desingularization.restrict w rc.l1) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvi, hxl, -, -, -, -, -, -, -, htriv, -, -, -, ⟨G, hG⟩, hl1, -⟩ := hC
  have hl1' : rc.l1 = IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) := SetLike.coe_injective hl1
  refine ⟨?_, fun c hc => ?_, ?_⟩
  · rw [IntermediateField.essFiniteType_iff]
    refine ⟨G ∪ Finset.univ.image rc.xn ∪ Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)), ?_⟩
    rw [hl1']
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union] at hz
      rcases hz with (hz | hz) | hz
      · apply IntermediateField.subset_adjoin
        left; left
        show z ∈ (rc.κS : Set Ω)
        rw [hG]; exact IntermediateField.subset_adjoin _ _ hz
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hz))
      · exact IntermediateField.subset_adjoin _ _ (Or.inr hz)
    · rw [IntermediateField.adjoin_le_iff]
      rintro z ((hz | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · have hz' : z ∈ (IntermediateField.adjoin rc.κ1 (G : Set Ω) : Set Ω) := by
          rw [← hG]; exact hz
        refine IntermediateField.adjoin.mono _ _ _ ?_ hz'
        intro y hy; simp [hy]
      · apply IntermediateField.subset_adjoin; simp
      · apply IntermediateField.subset_adjoin; simp
  · have h1 := htriv c (fun h0 => hc (Subtype.ext h0))
    have e : Desingularization.restrict w rc.l1 (algebraMap rc.κ1 rc.l1 c) = w (c : Ω) := rfl
    rw [e]; exact h1
  · have hpos := MonomialFractions.rationalRank_pos_of_isRankOneFunctionFieldValuation σ.κ σ.l σ.vff
    have hmem : rc.xn ⟨0, hpos⟩ ∈ rc.l1 := by
      rw [hl1']; exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨_, rfl⟩))
    refine ⟨⟨_, hmem⟩, ?_, ?_⟩
    · simpa [Desingularization.restrict] using hvi.1 ⟨0, hpos⟩
    · simpa [Desingularization.restrict] using ne_of_lt (hxl ⟨0, hpos⟩)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HigherDerivationExpansion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartRingsInCompletion
variable {p : ℕ} [Fact p.Prime]

theorem hasseTaylorExpansionOfFold : HasseTaylorExpansionOfFold.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hHy hF hf S1p hS1p
  have hv := HigherDerivationExpansion.isRankOneFunctionFieldValuation_foldBaseField σ j a rc hHy.2.2.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hff, -, -, -, -, S1, -, -, -, -,
    hfd⟩ := hHy.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, -, -, -, hw1, hHa, -, -, -, hsig, -, -, -, hδ, -⟩ := hfd hf
  have hEq : S1p' = S1p := Option.some.inj (hS1p'.symm.trans hS1p)
  subst hEq
  exact HigherDerivationExpansion.exists_hasSum_hasseTaylorExpansion_of_completion hΩ S1p' (chartCoordsArePBasis p Ω w rc.κ1 rc.l1 hff hv S1p') hHa rc.sig1 hδ hsig hw1 _
    (by rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.nextCoord, if_pos hf])

theorem chartRingsSubsetCompletionOfFold : ChartRingsSubsetCompletionOfFold.{u} p := chartRingsSubsetCompletionOfFold_of_hasseTaylor hasseTaylorExpansionOfFold

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseTaylorExpansion
