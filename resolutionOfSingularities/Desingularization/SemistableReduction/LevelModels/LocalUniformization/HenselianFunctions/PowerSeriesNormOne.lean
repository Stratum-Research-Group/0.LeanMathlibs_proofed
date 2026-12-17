import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitFlowCoeff
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]

theorem exists_norm_tsum_mul_pow_eq_one [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (β : ℕ → Ω) (N : ℕ) (θ : ℝ)
    (hθ : θ < 1) (hβ1 : ∀ e, ‖β e‖ ≤ 1) (hβN : ∀ e, N < e → ‖β e‖ ≤ θ) (e₀ : ℕ) (he₀ : e₀ ≤ N)
    (hβe : ‖β e₀‖ = 1) (hs : ∀ γ : Ω, ‖γ‖ = 1 → Summable (fun e => β e * γ ^ e)) :
    ∃ γ : Ω, ‖γ‖ = 1 ∧ ‖∑' e, β e * γ ^ e‖ = 1 := by
  classical
  let G : Polynomial Ω := ∑ e ∈ Finset.range (N + 1), Polynomial.C (β e) * X ^ e
  have hGc : ∀ i, G.coeff i = if i < N + 1 then β i else 0 := by
    intro i
    simp only [G]
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  obtain ⟨γ, hγ, hγS⟩ := exists_norm_eq_one_forall_norm_sub_eq_one hB ((G.roots.toFinset).filter (fun ρ => ‖ρ‖ ≤ 1))
    (fun s hs => (Finset.mem_filter.1 hs).2)
  refine ⟨γ, hγ, ?_⟩
  have hG1 : ‖G.eval γ‖ = 1 := by
    refine norm_eval_eq_one_of_norm_sub_roots_eq_one G (fun i => ?_) e₀ ?_ γ hγ
      (fun ρ hρ h1 => hγS ρ (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hρ, h1⟩))
    · rw [hGc]; split_ifs
      · exact hβ1 i
      · simp
    · rw [hGc, if_pos (by omega)]; exact hβe
  let f2 : ℕ → Ω := fun e => if e < N + 1 then β e * γ ^ e else 0
  have hf2s : Summable f2 := summable_of_ne_finset_zero (s := Finset.range (N + 1))
    (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])
  have hGe : G.eval γ = ∑' e, f2 e := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))
      (fun e he => by simp only [f2, Finset.mem_range] at he ⊢; rw [if_neg he])]
    simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl (fun e he => by simp only [f2, if_pos (Finset.mem_range.1 he)])
  have hdiff : ‖∑' e, β e * γ ^ e - G.eval γ‖ ≤ max θ 0 := by
    rw [hGe, ← (hs γ hγ).tsum_sub hf2s]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_right _ _) (fun e => ?_)
    simp only [f2]
    split_ifs with he
    · rw [sub_self, norm_zero]; exact le_max_right _ _
    · rw [sub_zero, norm_mul, norm_pow, hγ, one_pow, mul_one]
      exact le_max_of_le_left (hβN e (by omega))
  have hlt : ‖∑' e, β e * γ ^ e - G.eval γ‖ < 1 := lt_of_le_of_lt hdiff (max_lt hθ zero_lt_one)
  have hsplit : ∑' e, β e * γ ^ e = G.eval γ + (∑' e, β e * γ ^ e - G.eval γ) := by ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (by rw [hG1]; exact (ne_of_lt hlt).symm), hG1]
  exact max_eq_left hlt.le

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
