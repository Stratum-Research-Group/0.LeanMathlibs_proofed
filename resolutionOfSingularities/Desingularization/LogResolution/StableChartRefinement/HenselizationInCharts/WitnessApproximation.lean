import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.WitnessPolynomial
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z)

theorem exists_finset_normalizer_le_norm_sub_witnessInChart [IsAlgClosed Ω] (hzM : C.IsMonomial (z : Ω)) (hz1 : ‖(z : Ω)‖ < 1)
    (hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1) :
    ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ∀ (Z : Set Ω) (π' : C.R →ₐ[k] Ω), IsFlowTranslate k Ω A z c Z π π' →
      ‖π' D.gR - π D.gR‖ < ‖(D.μ : Ω)‖ → False := by
  classical
  set E0 := Nat.find hE with hE0
  set K : ℝ := (‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖)⁻¹ with hK
  have hbμ : 0 < ‖(D.b : Ω)‖ * ‖(D.μ : Ω)‖ := mul_pos (norm_pos_iff.2 D.denominator_ne_zero) (norm_pos_iff.2 D.normalizer_ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbμ hz1
  set N := max E0 n with hN
  have hKz : K * ‖(z : Ω)‖ ^ (N + 1) < 1 := by
    have h1 : ‖(z : Ω)‖ ^ (N + 1) ≤ ‖(z : Ω)‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hz1.le (by omega)
    rw [hK, inv_mul_lt_iff₀ hbμ, mul_one]
    exact lt_of_le_of_lt h1 hn
  set G := D.truncatedPoly N with hG
  refine ⟨(G.roots.toFinset).filter (fun ρ => ‖ρ‖ ≤ 1), fun s hs => (Finset.mem_filter.1 hs).2, ?_⟩
  intro π hπ c hc hS Z π' hmv hball
  have hz : ‖π z‖ = ‖(z : Ω)‖ := norm_apply_eq_of_isMonomial C hπ z hzM
  have hG1 : ‖G.eval c‖ = 1 := by
    refine norm_eval_eq_one_of_roots G (fun i => ?_) E0 ?_ c hc
      (fun ρ hρ h1 => hS ρ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hρ, h1⟩))
    · rw [hG, truncatedPoly_coeff]; split_ifs
      · exact norm_le_one_of_mem_centerRing C (D.witnessPolyCoeff i).2
      · simp
    · rw [hG, truncatedPoly_coeff, if_pos (by omega)]; exact D.norm_witnessPolyCoeff_find_eq_one hE
  have hlt := D.norm_tsum_witnessPolyCoeff_mul_pow_lt_one hπ hz hz1 hc hmv hball
  let f2 : ℕ → Ω := fun e => if e < N + 1 then (D.witnessPolyCoeff e : Ω) * c ^ e else 0
  have hf2s : Summable f2 := summable_of_ne_finset_zero (s := Finset.range (N + 1))
    (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])
  have hGe : G.eval c = ∑' e, f2 e := by
    rw [hG, truncatedPoly_eval, tsum_eq_sum (s := Finset.range (N + 1))
      (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])]
    exact Finset.sum_congr rfl (fun e he => by simp only [f2, if_pos (Finset.mem_range.1 he)])
  set Bf := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun e => ‖π (D.witnessPolyCoeff e) - D.witnessPolyCoeff e‖) with hBf
  have hBf1 : Bf < 1 := (Finset.sup'_lt_iff _).2 (fun e _ => norm_sub_lt_one_of_isInUnitBall hπ _)
  have hdiff : ‖∑' e, π (D.witnessPolyCoeff e) * c ^ e - G.eval c‖ < 1 := by
    rw [hGe, ← (D.summable_witnessPolyCoeff_mul_pow hπ hz hz1 hc).tsum_sub hf2s]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (C := max Bf (K * ‖(z : Ω)‖ ^ (N + 1))) (le_max_of_le_right
        (mul_nonneg (inv_nonneg.2 hbμ.le) (pow_nonneg (norm_nonneg _) _))) (fun e => ?_)) (max_lt hBf1 hKz)
    simp only [f2]
    split_ifs with he
    · rw [← sub_mul, norm_mul, norm_pow, hc, one_pow, mul_one]
      exact le_max_of_le_left (Finset.le_sup' (fun e => ‖π (D.witnessPolyCoeff e) - D.witnessPolyCoeff e‖) (Finset.mem_range.2 he))
    · rw [sub_zero, norm_mul, norm_pow, hc, one_pow, mul_one]
      refine le_max_of_le_right ((D.norm_apply_witnessPolyCoeff_le hπ hz e).trans ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz1.le (by omega))
        (inv_nonneg.2 hbμ.le)
  have : ‖G.eval c‖ < 1 := by
    have : G.eval c = (∑' e, π (D.witnessPolyCoeff e) * c ^ e) + -(∑' e, π (D.witnessPolyCoeff e) * c ^ e - G.eval c) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt (by rw [norm_neg]; exact hdiff))
  rw [hG1] at this
  exact lt_irrefl _ this

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
