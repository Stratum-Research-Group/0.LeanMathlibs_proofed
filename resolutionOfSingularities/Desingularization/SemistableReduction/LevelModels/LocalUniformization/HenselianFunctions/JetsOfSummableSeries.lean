import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TruncatedRootExpansion
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {g : Ω ≃ₐ[k] Ω} {z aj : Ω} {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem jet_eq_of_hasSum (f : L) (d : ℕ) (hd : ∀ e, d < e → A.coeff e f = 0)
    (hs : HasSum (fun e => A.coeff e f * (z * aj) ^ e) (g f)) (M : ℕ) (hM : d < M) : g f = jet A z aj f M := by
  rw [jet_eq_sum]
  refine hs.unique (hasSum_sum_of_ne_finset_zero fun e he => ?_)
  rw [Finset.mem_range, not_lt] at he
  rw [hd e (by omega), zero_mul]

theorem tailsMem_of_coeff_eventually_zero (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRS : ∀ x ∈ R, x ∈ S) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ S)
    (f : L) (hf : ∀ e, A.coeff e f ∈ R) (d : ℕ) (hd : ∀ e, d < e → A.coeff e f = 0)
    (hs : HasSum (fun e => A.coeff e f * (z * aj) ^ e) (g f)) : TailsMem A g z aj S f := by
  intro E
  have hgM := jet_eq_of_hasSum f d hd hs (max (d + 1) E) (by omega)
  have key : (g f - jet A z aj f E) / z ^ E =
      (PowerSeries.trunc (max (d + 1) E) (A.τ f) - PowerSeries.trunc E (A.τ f)).eval₂ (algebraMap L Ω) (z * aj)
        / z ^ E := by
    rw [hgM, jet, jet, Polynomial.eval₂_sub]
  rw [key]
  refine eval₂_div_pow_mem_of_coeff_eq_zero R hRS hz hz0 haj _ (coeff_sub_mem_of_coeff_mem R _ _ (coeff_trunc_toPowerSeries_mem (A := A) R f hf _)
    (coeff_trunc_toPowerSeries_mem (A := A) R f hf _)) E fun m hm => ?_
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (by omega), if_pos hm,
    sub_self]

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
