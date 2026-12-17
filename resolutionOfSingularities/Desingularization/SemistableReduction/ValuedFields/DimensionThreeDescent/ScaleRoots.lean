import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MonicRootBounds
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem scaleRoots_comp (μ : Kb[X]) (c : Kb) :
    (scaleRoots μ c).comp (C c * X) = C (c ^ μ.natDegree) * μ := by
  ext i
  rw [comp_C_mul_X_coeff, coeff_scaleRoots, coeff_C_mul]
  by_cases h : i ≤ μ.natDegree
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem eval_scaleRoots (Kc : Subfield Kb) (hsmall : ∀ r : ℝ, 0 < r → ∃ c ∈ Kc, c ≠ 0 ∧ ‖c‖ ≤ r)
    (θ₀ : Kb) (hsep : IsSeparable Kc θ₀) :
    ∃ c ∈ Kc, c ≠ 0 ∧ ∃ f : Kb[X], f.Monic ∧ (∀ i, f.coeff i ∈ Kc ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (c * θ₀) = 0 ∧ f.derivative.eval (c * θ₀) ≠ 0 := by
  set μ := (minpoly Kc θ₀).map (algebraMap Kc Kb) with hμ
  have hμm : μ.Monic := (minpoly.monic hsep.isIntegral).map _
  have hμθ : μ.eval θ₀ = 0 := by rw [hμ, eval_map_algebraMap]; exact minpoly.aeval _ _
  have hμ' : μ.derivative.eval θ₀ ≠ 0 := by
    rw [hμ, derivative_map, eval_map_algebraMap]
    exact (show (minpoly Kc θ₀).Separable from hsep).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hμK : ∀ i, μ.coeff i ∈ Kc := fun i => by rw [hμ, coeff_map]; exact ((minpoly Kc θ₀).coeff i).2
  set n := μ.natDegree
  set M : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), ‖μ.coeff i‖ with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), ‖μ.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hM0 : 0 < M := by linarith
  have hμM : ∀ i, ‖μ.coeff i‖ ≤ M := by
    intro i
    by_cases h : i ≤ n
    · have := Finset.single_le_sum (f := fun i => ‖μ.coeff i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      exact le_trans this (by linarith)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; linarith
  obtain ⟨c, hcK, hc0, hcM⟩ := hsmall (1 / M) (by positivity)
  have hc1 : ‖c‖ ≤ 1 := hcM.trans (by rw [div_le_one hM0]; exact hM1)
  refine ⟨c, hcK, hc0, scaleRoots μ c, (monic_scaleRoots_iff c).2 hμm, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [coeff_scaleRoots]; exact Kc.mul_mem (hμK i) (Kc.pow_mem hcK _)
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    by_cases h : i < n
    · have hp : ‖c‖ ^ (n - i) ≤ ‖c‖ := pow_le_of_le_one (norm_nonneg _) hc1 (by omega)
      calc ‖μ.coeff i‖ * ‖c‖ ^ (n - i) ≤ M * ‖c‖ := by
            apply mul_le_mul (hμM i) hp (by positivity) (by positivity)
        _ ≤ M * (1 / M) := by gcongr
        _ = 1 := by field_simp
    · by_cases h' : i = n
      · rw [h', hμm.coeff_natDegree, Nat.sub_self]; simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · rw [scaleRoots_eval_mul, hμθ, mul_zero]
  · intro h0
    have e := congrArg (fun q => q.eval θ₀) (congrArg derivative (scaleRoots_comp μ c))
    simp only [derivative_comp, derivative_C_mul, derivative_X, eval_mul, eval_C,
      eval_comp, eval_X, eval_one, mul_one] at e
    rw [h0, mul_zero] at e
    exact hμ' ((mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hc0))

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
