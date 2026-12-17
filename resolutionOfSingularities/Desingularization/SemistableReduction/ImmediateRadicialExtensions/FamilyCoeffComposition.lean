import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DoubleSeries
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem le_of_forall_pos_le_max {A B : ℝ} (hB : 0 ≤ B) (h : ∀ ε : ℝ, 0 < ε → A ≤ max B ε) : A ≤ B := by
  refine le_of_not_gt fun hAB => ?_
  have := h ((A + B) / 2) (by linarith)
  rcases le_max_iff.1 this with h1 | h1 <;> linarith

theorem exists_norm_familyCoeff_comp_sub_choose_le [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) (hgrp : HasGroupLawAtGenericPair η φ Λ) :
    ∃ cG : ℝ, 0 ≤ cG ∧ cG < 1 ∧ ∀ h l m,
      ‖η (familyCoeff θ m (familyCoeff θ l h) - ((m + l).choose l : K) * familyCoeff θ (m + l) h)‖ * Λ ^ (m + l) ≤
        cG * v h := by
  obtain ⟨b, b'', σ, hGP, hiso, hσ, cN, hcN, hD⟩ := hgrp
  have hb : ‖b‖ ≤ Λ := hGP.1.le
  have hb'' : ‖b''‖ ≤ Λ := hGP.2.1.le
  have hΛ := harc.pos.le
  refine ⟨max c' (max cN 0), le_max_of_le_left hc0, max_lt hc1 (max_lt hcN one_pos),
    fun h l m => ?_⟩
  have hS := (summable_iteratedDoubleSeriesTerm v η φ Λ θ c' hη harc hc1.le hkey hnull h hb hb'').hasSum.sub
    (summable_binomialDoubleSeriesTerm η Λ θ hΛ hnull h hb hb'').hasSum
  rw [tsum_iteratedDoubleSeriesTerm v η φ Λ θ c' hη harc hc1.le hkey hnull h hb hb'',
    tsum_binomialDoubleSeriesTerm η Λ θ hΛ hnull h hb hb''] at hS
  have hc := norm_tsum_familyCoeff_sub_tsumEval_add_le v η φ Λ θ c' hη harc hc0 hc1.le hkey hnull b b'' hb hb'' σ hiso hσ cN hD h
  apply le_of_forall_pos_le_max (by positivity)
  intro ε hε
  have ht : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p))
      atTop (nhds _) := hS
  have hmono : Tendsto (fun N => Finset.range N ×ˢ Finset.range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun a c hac => Finset.product_subset_product (Finset.range_mono hac) (Finset.range_mono hac))
      (fun x => ⟨max x.1 x.2 + 1, by simp only [Finset.mem_product, Finset.mem_range]; omega⟩)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((ht.comp hmono).eventually (Metric.ball_mem_nhds _ hε))
  set N := max N0 (m + l + 1)
  have hN := hN0 N (le_max_left _ _)
  simp only [Function.comp_apply, dist_eq_norm] at hN
  let arr : Fin N → Fin N → K := fun m' l' =>
    familyCoeff θ m' (familyCoeff θ l' h) - (((m' : ℕ) + l').choose l' : K) * familyCoeff θ ((m' : ℕ) + l') h
  have hG := hGP.2.2 N arr ⟨m, by omega⟩ ⟨l, by omega⟩
  have hsum : (∑ m' : Fin N, ∑ l' : Fin N, η (arr m' l') * b ^ (m' : ℕ) * b'' ^ (l' : ℕ)) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p) := by
    rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' (i, j) - binomialDoubleSeriesTerm η θ h b b'' (i, j)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun j => iteratedDoubleSeriesTerm η θ h b b'' (i, j) - binomialDoubleSeriesTerm η θ h b b'' (i, j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [arr, map_sub, map_mul, map_natCast, iteratedDoubleSeriesTerm, binomialDoubleSeriesTerm]
    ring
  rw [hsum] at hG
  refine hG.trans ?_
  set F := ∑ p ∈ Finset.range N ×ˢ Finset.range N, (iteratedDoubleSeriesTerm η θ h b b'' p - binomialDoubleSeriesTerm η θ h b b'' p)
  have e : F = (F - ((∑' l, tsumEval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l) -
      tsumEval (PowerSeries.map (η : K →+* P) (θ h)) (b + b''))) +
      ((∑' l, tsumEval (PowerSeries.map (η : K →+* P) (θ (familyCoeff θ l h))) b * b'' ^ l) -
      tsumEval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'')) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [max_comm]
  exact max_le_max hc hN.le

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
