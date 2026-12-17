import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RingBallSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

def toField (f : C.R) : L := ⟨f, mem_of_mem_ring C f.2⟩

theorem toField_add (f g : C.R) : toField C (f + g) = toField C f + toField C g := rfl
theorem toField_mul (f g : C.R) : toField C (f * g) = toField C f * toField C g := rfl
theorem toField_zero : toField C 0 = 0 := rfl
theorem toField_algebraMap (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) : toField C (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) = algebraMap k L r.1 := rfl

noncomputable def scaledCoeff (hα : FlowCoeffsIntegral A C (z : Ω)) (e : ℕ) (f : C.R) : C.R :=
  ⟨(z : Ω) ^ e * A.coeff e (toField C f), hα.1 (toField C f) f.2 e⟩

variable (hα : FlowCoeffsIntegral A C (z : Ω))

theorem coe_scaledCoeff (e : ℕ) (f : C.R) : (scaledCoeff A C z hα e f : Ω) = (z : Ω) ^ e * A.coeff e (toField C f) := rfl

theorem scaledCoeff_zero_apply (f : C.R) : scaledCoeff A C z hα 0 f = f := by
  apply Subtype.ext
  rw [coe_scaledCoeff, coeff_zero_apply, pow_zero, one_mul]
  rfl

theorem scaledCoeff_add (e : ℕ) (f g : C.R) : scaledCoeff A C z hα e (f + g) = scaledCoeff A C z hα e f + scaledCoeff A C z hα e g := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_scaledCoeff, coe_scaledCoeff, coe_scaledCoeff, toField_add, coeff_add, mul_add]

theorem scaledCoeff_algebraMap (e : ℕ) (r : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :
    scaledCoeff A C z hα e (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) = if e = 0 then algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r else 0 := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toField_algebraMap, coeff_algebraMap]
  split_ifs with h
  · subst h; simp; rfl
  · simp

theorem scaledCoeff_mul (e : ℕ) (f g : C.R) : scaledCoeff A C z hα e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, scaledCoeff A C z hα p.1 f * scaledCoeff A C z hα p.2 g := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toField_mul, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_scaledCoeff, coe_scaledCoeff, ← hp, pow_add]
  ring

theorem scaledCoeff_apply_zero (e : ℕ) : scaledCoeff A C z hα e 0 = 0 := by
  have h := scaledCoeff_add A C z hα e 0 0
  rw [add_zero] at h
  simpa using h

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
