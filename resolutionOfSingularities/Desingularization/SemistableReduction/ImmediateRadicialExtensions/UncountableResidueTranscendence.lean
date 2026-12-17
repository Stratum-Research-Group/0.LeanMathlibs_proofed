import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussNormBounded
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem norm_eval_le_sum_of_norm_eq (a y : ℕ → P) (hy : ∀ j, ‖y j‖ = ‖a j‖) (F : MvPolynomial ℕ P) :
    ‖MvPolynomial.eval y F‖ ≤
      ∑ d ∈ F.support, ‖F.coeff d‖ * ∏ i ∈ d.support, ‖a i‖ ^ d i := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_prod]
  simp [norm_pow, hy]

theorem exists_tendsto_norm_eval_ultrafilter (U : Ultrafilter ℕ) (H : ℕ → P ≃ₐ[k] P) (hH : ∀ n x, ‖H n x‖ = ‖x‖) (a : ℕ → P)
    (F : MvPolynomial ℕ P) : ∃ L : ℝ,
      Tendsto (fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖) (U : Filter ℕ) (𝓝 L) := by
  set B := ∑ d ∈ F.support, ‖F.coeff d‖ * ∏ i ∈ d.support, ‖a i‖ ^ d i
  have hc : IsCompact (Set.Icc (0 : ℝ) B) := isCompact_Icc
  obtain ⟨L, -, hL⟩ := hc.ultrafilter_le_nhds (U.map fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n => ⟨norm_nonneg _, norm_eval_le_sum_of_norm_eq a _ (fun j => hH n (a j)) F⟩)
  exact ⟨L, by rw [Ultrafilter.coe_map] at hL; exact hL⟩

end

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem eval_map_eq_map_eval_of_map_coeff_eq (H : P ≃ₐ[k] P) (a : ℕ → P) (F : MvPolynomial ℕ P) (hfix : ∀ I, H (F.coeff I) = F.coeff I) :
    MvPolynomial.eval (fun j => H (a j)) F = H (MvPolynomial.eval a F) := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, hfix]
  simp [map_pow]

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion
