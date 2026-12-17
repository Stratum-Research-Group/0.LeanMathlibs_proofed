import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldTaylorInclusion
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldedFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

noncomputable abbrev supAdjoinVariable (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : IntermediateField (nextGround σ rc) Ω :=
  nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯

theorem adicCompletion_subset_valuationClosure_of_adicExpansion (R : Subring Ω) (T : Subfield Ω) (DD : ℕ → Ω → Ω) (sg : Ω → Ω) (δ : Ω)
    (hδ : w δ < 1) (hδT : δ ∈ T) (hsT : ∀ g ∈ R, sg g ∈ T)
    (hD0 : ∀ g ∈ adicCompletion w R, DD 0 g = g) (hDh : ∀ j, ∀ g ∈ adicCompletion w R, DD j g ∈ adicCompletion w R)
    (hR1 : ∀ g ∈ R, w g ≤ 1)
    (hS : ∀ g ∈ R, ValuationHasSum w (fun i => DD i g * δ ^ i) (sg g)) :
    ∀ f ∈ adicCompletion w R, f ∈ valuationClosure w T := by
  have P : ∀ N : ℕ, ∀ f ∈ adicCompletion w R, ∀ ε : ℝ≥0, w δ ^ N < ε → ∃ t ∈ T, w (f - t) < ε := by
    intro N
    induction N with
    | zero =>
      intro f hf ε hε
      rw [pow_zero] at hε
      obtain ⟨r, -, hr⟩ := hf
      obtain ⟨M, hM⟩ := hr ε (lt_trans zero_lt_one hε)
      refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero, show f = (f - r M) + r M by ring]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (hM M le_rfl) (lt_of_le_of_lt (hR1 _ (r M).2) hε))
    | succ N ih =>
      intro f hf ε hε
      have hε0 : 0 < ε := lt_of_le_of_lt zero_le hε
      obtain ⟨r, -, hr⟩ := hf
      obtain ⟨M, hM⟩ := hr ε hε0
      have hgR : (r M : Ω) ∈ R := (r M).2
      have hgh : (r M : Ω) ∈ adicCompletion w R := ExchangeNextChart.mem_adicCompletion_of_mem R hgR
      obtain ⟨K, hK⟩ := hS _ hgR ε hε0
      have hK' := hK (K + 1) (Nat.le_succ K)
      rw [Finset.sum_range_succ'] at hK'
      have hterm : ∀ i : ℕ, ∃ t ∈ T, w ((DD (i + 1) (r M) - t) * δ ^ (i + 1)) < ε := by
        intro i
        by_cases hθ : w δ = 0
        · refine ⟨0, zero_mem _, ?_⟩
          rw [map_mul, map_pow, hθ, zero_pow (Nat.succ_ne_zero i), mul_zero]; exact hε0
        · have hθ0 : 0 < w δ := pos_iff_ne_zero.2 hθ
          obtain ⟨t, htT, ht⟩ := ih _ (hDh (i + 1) _ hgh) (ε / w δ) (by
            rw [lt_div_iff₀ hθ0, ← pow_succ]; exact hε)
          refine ⟨t, htT, ?_⟩
          rw [map_mul, map_pow]
          calc w (DD (i + 1) (r M) - t) * w δ ^ (i + 1) ≤ w (DD (i + 1) (r M) - t) * w δ :=
                mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hδ.le (Nat.succ_ne_zero i)) zero_le
            _ < ε / w δ * w δ := mul_lt_mul_of_pos_right ht hθ0
            _ = ε := div_mul_cancel₀ ε hθ
      choose t htT ht using hterm
      refine ⟨sg (r M) - ∑ i ∈ Finset.range K, t i * δ ^ (i + 1),
        sub_mem (hsT _ hgR) (sum_mem fun i _ => mul_mem (htT i) (pow_mem hδT _)), ?_⟩
      have e : f - (sg (r M) - ∑ i ∈ Finset.range K, t i * δ ^ (i + 1)) =
          ((f - r M) - (sg (r M) - (∑ i ∈ Finset.range K, DD (i + 1) (r M) * δ ^ (i + 1) + DD 0 (r M) * δ ^ 0)))
          - ∑ i ∈ Finset.range K, (DD (i + 1) (r M) - t i) * δ ^ (i + 1) := by
        rw [hD0 _ hgh, pow_zero, mul_one]
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [e]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt (lt_of_le_of_lt (w.map_sub _ _) (max_lt (hM M le_rfl) hK')) ?_)
      exact Valuation.map_sum_lt w hε0.ne' (fun i _ => ht i)
  intro f hf
  refine (mem_valuationClosure w).2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
  exact P N f hf ε hN

theorem generators_mem_valuationClosure_of_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = true) :
    (∀ x ∈ rc.κS, x ∈ valuationClosure w (supAdjoinVariable σ.toUniformizationState rc).toSubfield) ∧ (∀ k, rc.xn k ∈ valuationClosure w (supAdjoinVariable σ.toUniformizationState rc).toSubfield) ∧
    (∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ valuationClosure w (supAdjoinVariable σ.toUniformizationState rc).toSubfield) ∧
    rc.ζ ∈ valuationClosure w (supAdjoinVariable σ.toUniformizationState rc).toSubfield := by
  classical
  obtain ⟨-, -, -, -, -, hc, -, -, -, -, -, -, -, -, hbd, hUc, -, hWS, -, -, -, -, -, -, -, -, S1, -, hS1r, -, -,
    hfd⟩ := id hC
  obtain ⟨S1p, hS1p, hRef, -, -, -, -, -, -, hw1, hHa, -, -, -, hsigS, -, -, -, hδ, -, -⟩ := hfd hf
  set T : Subfield Ω := (supAdjoinVariable σ.toUniformizationState rc).toSubfield with hTdef
  have hl33 : ∀ x ∈ nextField σ.toUniformizationState rc, x ∈ T := fun x hx =>
    (le_sup_left : nextField σ.toUniformizationState rc ≤ supAdjoinVariable σ.toUniformizationState rc) hx
  have hU' : nextCoord σ.toUniformizationState rc ∈ T := (le_sup_right : (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ supAdjoinVariable σ.toUniformizationState rc)
    (IntermediateField.mem_adjoin_simple_self _ _)
  have hgen : ∀ x ∈ nextFieldGenerators σ.toUniformizationState rc, x ∈ T := fun x hx => hl33 _ (IntermediateField.subset_adjoin _ _ hx)
  have hsT : ∀ g ∈ S1p.ambientSubring, rc.sig1 g ∈ T := fun g hg => hgen _ (by
    rw [nextFieldGenerators, if_pos hf, hS1p]; exact Or.inl ⟨g, hg, rfl⟩)
  have hζT : rc.ζ ∈ T := hgen _ (by rw [nextFieldGenerators, if_pos hf]; exact Or.inr rfl)
  have hw1R : rc.w1 ∈ adicCompletion w S1p.ambientSubring := ExchangeNextChart.mem_adicCompletion_of_mem _ hw1
  have hsw : rc.sig1 rc.w1 = rc.w1 + (if rc.w1log then rc.w1 else 1) * rc.δ1 := by
    have h := ExchangeNextChart.eq_sum_range_of_valuationHasSum 2 (fun i hi => by rw [hHa.2.2.2.2.2.2 i hi, zero_mul]) (hsigS _ hw1)
    rw [h, Finset.sum_range_succ, Finset.sum_range_one, hHa.1 _ hw1R, hHa.2.2.2.2.2.1]
    ring
  have hδT : rc.δ1 ∈ T := by
    have h1 : w (1 + rc.δ1) = 1 := by
      rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
    have h10 : (1 + rc.δ1) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    have hU := hU'
    unfold nextCoord at hU
    rw [if_pos hf] at hU
    cases hl : rc.w1log
    · simp only [hl, Bool.false_eq_true, if_false] at hsw hU
      rw [hsw, show rc.w1 - (rc.w1 + 1 * rc.δ1) = -rc.δ1 by ring] at hU
      simpa using neg_mem hU
    · simp only [hl, if_true] at hsw hU
      have hw0 : rc.w1 ≠ 0 := by
        rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf', _⟩
        · rw [hi]; exact fun h => S1p.chart.2.1.1 i (Subtype.ext h)
        · rw [hl] at hf'; exact absurd hf' (by decide)
      rw [hsw, show rc.w1 + rc.w1 * rc.δ1 = rc.w1 * (1 + rc.δ1) by ring, div_mul_cancel_left₀ hw0] at hU
      have e : rc.δ1 = (((1 + rc.δ1)⁻¹ - 1) + 1)⁻¹ - 1 := by rw [sub_add_cancel, inv_inv]; ring
      rw [e]
      exact sub_mem (inv_mem (add_mem hU (one_mem _))) (one_mem _)
  have hS1pc : ∀ f ∈ adicCompletion w S1p.ambientSubring, f ∈ valuationClosure w T :=
    adicCompletion_subset_valuationClosure_of_adicExpansion S1p.ambientSubring T rc.DD1 rc.sig1 rc.δ1 hδ hδT hsT hHa.1 hHa.2.2.1
      (fun g hg => ExchangeNextChart.valuation_le_one_of_mem_ambientSubring S1p hg) hsigS
  have hS1sub : ∀ f ∈ S1.ambientSubring, f ∈ valuationClosure w T := fun f hf' => hS1pc f (ExchangeNextChart.mem_adicCompletion_of_mem _ (NextChart.mem_ambientSubring_of_refinesMonomially hRef hf'))
  have hadj : ∀ g ∈ Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))),
      g ∈ valuationClosure w T := fun g hg =>
    hS1sub g ((hS1r g).2 ⟨g, hg, 1, one_mem _, map_one w, (div_one g).symm⟩)
  have hκST : ∀ x ∈ rc.κS, x ∈ valuationClosure w T := fun x hx => hadj x (Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : rc.κS))
  have hxT : ∀ k, rc.xn k ∈ valuationClosure w T := fun k => hadj _ (Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩))
  have hyT : ∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ valuationClosure w T := fun k => hadj _ (Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩))
  have hζc : rc.ζ ∈ valuationClosure w T := le_valuationClosure w T hζT
  exact ⟨hκST, hxT, hyT, hζc⟩

theorem foldBaseField_subset_valuationClosure_of_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = true) :
    ∀ x ∈ rc.l1, x ∈ valuationClosure w (supAdjoinVariable σ.toUniformizationState rc).toSubfield := by
  obtain ⟨hκST, hxT, hyT, -⟩ := generators_mem_valuationClosure_of_folded σ j a rc hC hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hκ1S, -, -, -, -, -, hl1, -⟩ := id hC
  intro x hx0
  have h1 : x ∈ (rc.l1 : Set Ω) := hx0
  rw [hl1, NextChart.coe_adjoin_eq_closure_union] at h1
  refine (Subfield.closure_le.2 (Set.union_subset (fun y hy => hκST y (hκ1S hy)) ?_)) h1
  rintro y ((hy | ⟨k, rfl⟩) | ⟨i, rfl⟩)
  · exact hκST y hy
  · exact hxT k
  · exact hyT i

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldedFieldConditions


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldedFieldConditions

variable {p : ℕ} [Fact p.Prime]

theorem foldTaylorInclusionForAll : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion.FoldTaylorInclusionForAll.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  exact foldBaseField_subset_valuationClosure_of_folded σ j a rc hH.2.2.1.1 hf

theorem fieldConditionsOfFold : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions.FieldConditionsOfFold.{u} p :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldTaylorInclusion.foldFieldConditions_of_foldTaylorInclusionForAll foldTaylorInclusionForAll

theorem fieldProperties : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.HasNextFieldInvariantsOfStepHypotheses.{u} p :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions.fieldConditions_of_fieldConditionsOfFold fieldConditionsOfFold

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldedFieldConditions
