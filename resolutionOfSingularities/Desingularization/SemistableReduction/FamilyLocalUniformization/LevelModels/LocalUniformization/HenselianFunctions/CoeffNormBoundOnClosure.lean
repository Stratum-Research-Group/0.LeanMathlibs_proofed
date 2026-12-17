import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MonomialVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace BallDynamics.GenericPush.ValueRing
noncomputable section

section
variable {Ω : Type u} [NormedField Ω]

theorem norm_coeff_le_norm_eval_of_mem_closure {e : ℕ} (R0 : Subring Ω) (x : Fin e → Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (p : MvPolynomial (Fin e) Ω) (hp : ∀ d, p.coeff d ∈ Subfield.closure (R0 : Set Ω)) (d : Fin e →₀ ℕ) :
    ‖p.coeff d‖ ≤ ‖eval x p‖ := by
  classical
  have hz : ∀ d, ∃ z ∈ R0, z ≠ 0 ∧ z * p.coeff d ∈ R0 := by
    intro d
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hp d)
    rw [Subring.closure_eq] at hy hz
    by_cases h0 : z = 0
    · refine ⟨1, R0.one_mem, one_ne_zero, ?_⟩
      rw [← hyz, h0, div_zero, mul_zero]
      exact R0.zero_mem
    · refine ⟨z, hz, h0, ?_⟩
      rw [← hyz, mul_div_cancel₀ _ h0]
      exact hy
  choose z hzR hz0 hzm using hz
  have hD0 : (∏ d ∈ p.support, z d) ≠ 0 := Finset.prod_ne_zero_iff.2 fun d _ => hz0 d
  have hDm : ∀ d, (∏ d ∈ p.support, z d) * p.coeff d ∈ R0 := by
    intro d
    by_cases hd : d ∈ p.support
    · rw [← Finset.mul_prod_erase _ _ hd, mul_comm (z d), mul_assoc]
      exact R0.mul_mem (R0.prod_mem fun i _ => hzR i) (hzm d)
    · rw [MvPolynomial.notMem_support_iff.1 hd, mul_zero]
      exact R0.zero_mem
  have key := h (C (∏ d ∈ p.support, z d) * p) (fun d => by rw [coeff_C_mul]; exact hDm d) d
  rw [coeff_C_mul, map_mul, eval_C, norm_mul, norm_mul] at key
  exact le_of_mul_le_mul_left key (norm_pos_iff.2 hD0)

theorem norm_coeff_le_norm_eval_of_mem_range {e : ℕ} {A : Type*} [CommRing A] (φ : A →+* Ω) (x : Fin e → Ω)
    (h : ∀ (q : MvPolynomial (Fin e) A) d, ‖φ (q.coeff d)‖ ≤ ‖eval₂ φ x q‖) :
    ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ φ.range) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖ := by
  intro q hq d
  obtain ⟨q', rfl⟩ : q ∈ Set.range (map φ) := by
    refine mem_range_map_iff_coeffs_subset.2 ?_
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hq n
  rw [coeff_map, eval_map]
  exact h q' d

theorem norm_eq_one_of_norm_coeff_le {e : ℕ} (R0 : Subring Ω) (x : Fin e → Ω)
    (h : ∀ q : MvPolynomial (Fin e) Ω, (∀ d, q.coeff d ∈ R0) → ∀ d, ‖q.coeff d‖ ≤ ‖eval x q‖)
    (hle : ∀ i, ‖x i‖ ≤ 1) (i : Fin e) : ‖x i‖ = 1 := by
  classical
  refine le_antisymm (hle i) ?_
  have key := h (X i) (fun d => by
    rw [coeff_X]
    split_ifs
    · exact R0.one_mem
    · exact R0.zero_mem) (Finsupp.single i 1)
  rwa [coeff_X, if_pos rfl, eval_X, norm_one] at key
end

end
end BallDynamics.GenericPush.ValueRing
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
