import Desingularization.LogResolution.StableChartRefinement.UnitBallPowerSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace RingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

def chartRingToField (f : C.R) : L := ⟨f, mem_of_mem_centerRing C f.2⟩

theorem chartRingToField_add (f g : C.R) : chartRingToField C (f + g) = chartRingToField C f + chartRingToField C g := rfl
theorem chartRingToField_mul (f g : C.R) : chartRingToField C (f * g) = chartRingToField C f * chartRingToField C g := rfl
theorem chartRingToField_zero : chartRingToField C 0 = 0 := rfl
theorem chartRingToField_algebraMap (r : k) : chartRingToField C (algebraMap k C.R r) = algebraMap k L r := rfl

noncomputable def scaledFlowCoeff (hα : ScaledCoeffsIntegral A C (z : Ω)) (e : ℕ) (f : C.R) : C.R :=
  ⟨(z : Ω) ^ e * A.coeff e (chartRingToField C f), hα.1 (chartRingToField C f) f.2 e⟩

variable (hα : ScaledCoeffsIntegral A C (z : Ω))

theorem coe_scaledFlowCoeff (e : ℕ) (f : C.R) : (scaledFlowCoeff A C z hα e f : Ω) = (z : Ω) ^ e * A.coeff e (chartRingToField C f) := rfl

theorem scaledFlowCoeff_zero_apply (f : C.R) : scaledFlowCoeff A C z hα 0 f = f := by
  apply Subtype.ext; rw [coe_scaledFlowCoeff, coeff_zero_apply, pow_zero, one_mul]; rfl

theorem scaledFlowCoeff_add (e : ℕ) (f g : C.R) : scaledFlowCoeff A C z hα e (f + g) = scaledFlowCoeff A C z hα e f + scaledFlowCoeff A C z hα e g := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_scaledFlowCoeff, coe_scaledFlowCoeff, coe_scaledFlowCoeff, chartRingToField_add, coeff_add, mul_add]

theorem scaledFlowCoeff_algebraMap (e : ℕ) (r : k) :
    scaledFlowCoeff A C z hα e (algebraMap k C.R r) = if e = 0 then algebraMap k C.R r else 0 := by
  apply Subtype.ext
  rw [coe_scaledFlowCoeff, chartRingToField_algebraMap, coeff_algebraMap]
  split_ifs with h
  · subst h; simp
  · simp

theorem scaledFlowCoeff_mul (e : ℕ) (f g : C.R) : scaledFlowCoeff A C z hα e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, scaledFlowCoeff A C z hα p.1 f * scaledFlowCoeff A C z hα p.2 g := by
  apply Subtype.ext
  rw [coe_scaledFlowCoeff, chartRingToField_mul, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_scaledFlowCoeff, coe_scaledFlowCoeff, ← hp, pow_add]; ring

theorem scaledFlowCoeff_apply_zero (e : ℕ) : scaledFlowCoeff A C z hα e 0 = 0 := by
  have h := scaledFlowCoeff_add A C z hα e 0 0
  rw [add_zero] at h
  simpa using h

end RingFormIffBallForm
end Desingularization.LogResolution.PushedBall
