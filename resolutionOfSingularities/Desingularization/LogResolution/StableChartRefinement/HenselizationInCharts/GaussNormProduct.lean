import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.MonomialNormalizedCoefficients
open Polynomial
universe u
namespace Desingularization.LogResolution.FormalFlows
namespace RingAlphaBetaBallCriterion
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem normAbsoluteValue_apply (x : Ω) : NormedField.toAbsoluteValue Ω x = ‖x‖ := rfl

theorem isNonarchimedean_normAbsoluteValue : IsNonarchimedean (NormedField.toAbsoluteValue Ω) :=
  IsUltrametricDist.isNonarchimedean_norm

theorem gaussNorm_X_sub_C (ρ : Ω) :
    (X - C ρ).gaussNorm (NormedField.toAbsoluteValue Ω) 1 = max 1 ‖ρ‖ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (X - C ρ).exists_eq_gaussNorm (NormedField.toAbsoluteValue Ω) 1
    rw [hi, one_pow, mul_one, normAbsoluteValue_apply]
    rcases i with _ | _ | i
    · simp
    · simp
    · rw [coeff_sub, coeff_X, coeff_C]; simp
  · apply max_le
    · have := (X - C ρ).le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one 1
      simpa [coeff_X, coeff_C, normAbsoluteValue_apply] using this
    · have := (X - C ρ).le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one 0
      simpa [coeff_X, coeff_C, normAbsoluteValue_apply] using this

theorem gaussNorm_prod_X_sub_C (m : Multiset Ω) :
    (m.map (fun ρ => X - C ρ)).prod.gaussNorm (NormedField.toAbsoluteValue Ω) 1
      = (m.map (fun ρ => max 1 ‖ρ‖)).prod := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      Polynomial.gaussNorm_C, normAbsoluteValue_apply, norm_one]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.gaussNorm_mul isNonarchimedean_normAbsoluteValue zero_lt_one, ih,
      gaussNorm_X_sub_C, Multiset.map_cons, Multiset.prod_cons]

theorem norm_eval_prod_X_sub_C (m : Multiset Ω) (c : Ω) :
    ‖((m.map (fun ρ => X - C ρ)).prod).eval c‖ = (m.map (fun ρ => ‖c - ρ‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.prod_cons, eval_mul, norm_mul, ih]

theorem norm_eval_eq_one_of_roots [IsAlgClosed Ω] (G : Polynomial Ω) (hG : ∀ i, ‖G.coeff i‖ ≤ 1) (j : ℕ)
    (hj : ‖G.coeff j‖ = 1) (c : Ω) (hc : ‖c‖ = 1)
    (hroot : ∀ ρ ∈ G.roots, ‖ρ‖ ≤ 1 → ‖c - ρ‖ = 1) : ‖G.eval c‖ = 1 := by
  have hgN : G.gaussNorm (NormedField.toAbsoluteValue Ω) 1 = 1 := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := G.exists_eq_gaussNorm (NormedField.toAbsoluteValue Ω) 1
      rw [hi, one_pow, mul_one, normAbsoluteValue_apply]; exact hG i
    · have := G.le_gaussNorm (NormedField.toAbsoluteValue Ω) zero_le_one j
      rwa [normAbsoluteValue_apply, hj, one_pow, mul_one] at this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := G))
  have heq : (G.roots.map (fun ρ => ‖c - ρ‖)).prod
      = (G.roots.map (fun ρ => max 1 ‖ρ‖)).prod := by
    congr 1
    refine Multiset.map_congr rfl (fun ρ hρ => ?_)
    by_cases h : ‖ρ‖ ≤ 1
    · rw [hroot ρ hρ h, max_eq_left h]
    · rw [not_le] at h
      rw [max_eq_right h.le, ← norm_neg, neg_sub, sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg, hc]; exact ne_of_gt h), norm_neg, hc, max_eq_left h.le]
  rw [← hsplit, eval_mul, eval_C, norm_mul, norm_eval_prod_X_sub_C, heq]
  rw [← hsplit, Polynomial.gaussNorm_mul isNonarchimedean_normAbsoluteValue zero_lt_one, gaussNorm_prod_X_sub_C, Polynomial.gaussNorm_C,
    normAbsoluteValue_apply] at hgN
  exact hgN

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
