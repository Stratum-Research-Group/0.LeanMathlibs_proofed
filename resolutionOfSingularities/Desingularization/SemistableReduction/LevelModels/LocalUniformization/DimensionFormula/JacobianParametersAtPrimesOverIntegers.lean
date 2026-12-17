import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

def ExistsJacobianParametersAtPrimeOverIntegers {k : Type u} [Field k] (vk : Valuation k NNReal) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
  (q : Ideal (MvPolynomial σ vk.integer)), q.IsPrime →
  ∃ (c' d' : ℕ) (y'' : Fin c' → MvPolynomial σ vk.integer) (W'' : Fin d' → MvPolynomial σ vk.integer) (h : σ ≃ (Fin c' ⊕ Fin d')),
    (∀ j, y'' j ∈ q) ∧
    (∀ f ∈ q, ∃ t ∉ q, t * f ∈ Ideal.span (Set.range y'' ∪ {x | x ∈ q ∧ ∃ a : vk.integer, x = MvPolynomial.C a})) ∧
    (∀ P : MvPolynomial (Fin d') vk.integer, (∃ n, vk ((P.coeff n : vk.integer) : k) = 1) → MvPolynomial.aeval W'' P ∉ q) ∧
    (∀ G : MvPolynomial σ vk.integer, ∃ P : MvPolynomial (Option (Fin d')) vk.integer,
      MvPolynomial.aeval (fun o => Option.elim o G W'') P ∈ q ∧
      MvPolynomial.aeval (fun o => Option.elim o G W'') (MvPolynomial.pderiv none P) ∉ q) ∧
    Matrix.det (Matrix.of fun (i l : Fin c' ⊕ Fin d') =>
      MvPolynomial.pderiv (h.symm l) (Sum.elim y'' W'' i)) ∉ q

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem exists_map_integer_eq_of_valuation_coeff_le_one {τ : Type} (P : MvPolynomial τ k) (h : ∀ n, vk (P.coeff n) ≤ 1) :
    ∃ P₀ : MvPolynomial τ vk.integer, MvPolynomial.map (algebraMap vk.integer k) P₀ = P :=
  (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap vk.integer k) (x := P)).2 (by
    intro x hx
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, h n⟩, rfl⟩)

theorem exists_isPrimitive_C_inv_mul {τ : Type} (P : MvPolynomial τ k) (hP : P ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ (∃ n, c = P.coeff n) ∧ IsPrimitive vk (MvPolynomial.C c⁻¹ * P) := by
  classical
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun h => hP (MvPolynomial.support_eq_empty.1 h))
  obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image P.support (fun n => vk (P.coeff n)) hne
  have hc0 : P.coeff n0 ≠ 0 := MvPolynomial.mem_support_iff.1 hn0
  have hv0 : vk (P.coeff n0) ≠ 0 := (Valuation.ne_zero_iff vk).2 hc0
  refine ⟨P.coeff n0, hc0, ⟨n0, rfl⟩, fun m => ?_, n0, ?_⟩
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hm : m ∈ P.support
    · calc (vk (P.coeff n0))⁻¹ * vk (P.coeff m) ≤ (vk (P.coeff n0))⁻¹ * vk (P.coeff n0) := mul_le_mul' le_rfl (hmax m hm)
        _ = 1 := inv_mul_cancel₀ hv0
    · have h0 : P.coeff m = 0 := by
        by_contra h; exact hm (MvPolynomial.mem_support_iff.2 h)
      rw [h0, map_zero, mul_zero]; exact zero_le_one
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_cancel₀ hv0]
end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
