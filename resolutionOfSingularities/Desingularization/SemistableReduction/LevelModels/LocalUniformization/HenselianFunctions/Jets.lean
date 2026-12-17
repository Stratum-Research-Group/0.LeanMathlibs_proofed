import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableFlowCoefficients
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Jets
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (g : Ω ≃ₐ[k] Ω) (z aj : Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)

noncomputable def jet (f : L) (E : ℕ) : Ω := (PowerSeries.trunc E (A.τ f)).eval₂ (algebraMap L Ω) (z * aj)

def TailsMem (f : L) : Prop := ∀ E, (g f - jet A z aj f E) / z ^ E ∈ S

theorem jet_eq_sum (f : L) (E : ℕ) : jet A z aj f E = ∑ e ∈ Finset.range E, A.coeff e f * (z * aj) ^ e := by
  rw [jet, PowerSeries.trunc_apply, Polynomial.eval₂_finsetSum, Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval₂_monomial]; rfl

variable {A z aj S}
variable (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRS : ∀ x ∈ R, x ∈ S) (hz : z ∈ R) (hz0 : z ≠ 0) (haj : aj ∈ S)
include hRS hz hz0 haj

theorem eval₂_div_pow_mem_of_coeff_eq_zero (D : L[X]) (hD : ∀ m, ((D.coeff m : L) : Ω) ∈ R) (E : ℕ) (h0 : ∀ m < E, D.coeff m = 0) :
    D.eval₂ (algebraMap L Ω) (z * aj) / z ^ E ∈ S := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  by_cases hi : i < E
  · rw [h0 i hi, map_zero, zero_mul, zero_div]; exact zero_mem _
  · obtain ⟨d, rfl⟩ : ∃ d, i = E + d := ⟨i - E, by omega⟩
    have : algebraMap L Ω (D.coeff (E + d)) * (z * aj) ^ (E + d) / z ^ E =
        ((D.coeff (E + d) : L) : Ω) * z ^ d * aj ^ (E + d) := by
      rw [IntermediateField.algebraMap_apply]
      field_simp
      ring
    rw [this]
    exact mul_mem (mul_mem (hRS _ (hD _)) (pow_mem (hRS _ hz) _)) (pow_mem haj _)

omit hRS hz hz0 haj in
theorem coeff_mul_mem_of_coeff_mem (p q : L[X]) (hp : ∀ m, ((p.coeff m : L) : Ω) ∈ R) (hq : ∀ m, ((q.coeff m : L) : Ω) ∈ R) :
    ∀ m, (((p * q).coeff m : L) : Ω) ∈ R := fun m => by
  rw [Polynomial.coeff_mul]; push_cast
  exact sum_mem fun x _ => mul_mem (hp _) (hq _)

omit hRS hz hz0 haj in
theorem coeff_sub_mem_of_coeff_mem (p q : L[X]) (hp : ∀ m, ((p.coeff m : L) : Ω) ∈ R) (hq : ∀ m, ((q.coeff m : L) : Ω) ∈ R) :
    ∀ m, (((p - q).coeff m : L) : Ω) ∈ R := fun m => by
  rw [Polynomial.coeff_sub]; push_cast; exact sub_mem (hp _) (hq _)

omit hRS hz hz0 haj in
theorem coeff_trunc_toPowerSeries_mem (f : L) (hf : ∀ e, A.coeff e f ∈ R) (E : ℕ) :
    ∀ m, (((PowerSeries.trunc E (A.τ f)).coeff m : L) : Ω) ∈ R := fun m => by
  rw [PowerSeries.coeff_trunc]
  split_ifs
  · exact hf m
  · rw [IntermediateField.coe_zero]; exact zero_mem _

theorem jet_mem (f : L) (hf : ∀ e, A.coeff e f ∈ R) (E : ℕ) : jet A z aj f E ∈ S := by
  rw [jet_eq_sum]
  exact sum_mem fun e _ => mul_mem (hRS _ (hf e)) (pow_mem (mul_mem (hRS _ hz) haj) _)

theorem jet_mul_sub_jet_div_pow_mem (f h : L) (hf : ∀ e, A.coeff e f ∈ R) (hh : ∀ e, A.coeff e h ∈ R) (E : ℕ) :
    (jet A z aj f E * jet A z aj h E - jet A z aj (f * h) E) / z ^ E ∈ S := by
  have hfh : ∀ e, A.coeff e (f * h) ∈ R := fun e => by
    rw [FlowRingFormIffBallForm.coeff_mul]; exact sum_mem fun p _ => mul_mem (hf _) (hh _)
  have key : jet A z aj f E * jet A z aj h E - jet A z aj (f * h) E =
      (PowerSeries.trunc E (A.τ f) * PowerSeries.trunc E (A.τ h) - PowerSeries.trunc E (A.τ (f * h))).eval₂
        (algebraMap L Ω) (z * aj) := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, jet, jet, jet]
  rw [key]
  refine eval₂_div_pow_mem_of_coeff_eq_zero R hRS hz hz0 haj _ (coeff_sub_mem_of_coeff_mem R _ _ (coeff_mul_mem_of_coeff_mem R _ _ (coeff_trunc_toPowerSeries_mem (A := A) R f hf E)
    (coeff_trunc_toPowerSeries_mem (A := A) R h hh E)) (coeff_trunc_toPowerSeries_mem (A := A) R (f * h) hfh E)) E ?_
  intro m hm
  have h1 := congrArg (fun p => Polynomial.coeff p m)
    (PowerSeries.trunc_trunc_mul_trunc (n := E) (A.τ f) (A.τ h))
  simp only [PowerSeries.coeff_trunc, if_pos hm] at h1
  rw [← Polynomial.coe_mul, Polynomial.coeff_coe] at h1
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hm, map_mul, h1, sub_self]

end Jets
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
