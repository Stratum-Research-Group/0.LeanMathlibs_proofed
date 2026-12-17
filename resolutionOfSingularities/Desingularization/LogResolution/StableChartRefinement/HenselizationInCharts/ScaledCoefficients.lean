import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.UnitBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

def toFieldElem (f : C.R) : L := ⟨f, mem_of_mem_centerRing C f.2⟩

theorem toFieldElem_add (f g : C.R) : toFieldElem C (f + g) = toFieldElem C f + toFieldElem C g := rfl
theorem toFieldElem_mul (f g : C.R) : toFieldElem C (f * g) = toFieldElem C f * toFieldElem C g := rfl
theorem toFieldElem_zero : toFieldElem C 0 = 0 := rfl
theorem toFieldElem_algebraMap (r : k) : toFieldElem C (algebraMap k C.R r) = algebraMap k L r := rfl

noncomputable def scaledCoeff (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) (e : ℕ) (f : C.R) : C.R :=
  ⟨(z : Ω) ^ e * A.coeff e (toFieldElem C f), hα.1 (toFieldElem C f) f.2 e⟩

variable (hα : ScaledCoeffsMemCenterRing A C (z : Ω))

theorem coe_scaledCoeff (e : ℕ) (f : C.R) : (scaledCoeff A C z hα e f : Ω) = (z : Ω) ^ e * A.coeff e (toFieldElem C f) := rfl

theorem scaledCoeff_zero_eq_self (f : C.R) : scaledCoeff A C z hα 0 f = f := by
  apply Subtype.ext
  rw [coe_scaledCoeff, coeff_zero_eq_self, pow_zero, one_mul]
  rfl

theorem scaledCoeff_add (e : ℕ) (f g : C.R) :
    scaledCoeff A C z hα e (f + g) = scaledCoeff A C z hα e f + scaledCoeff A C z hα e g := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, coe_scaledCoeff, coe_scaledCoeff, coe_scaledCoeff, toFieldElem_add, coeff_add, mul_add]

theorem scaledCoeff_algebraMap (e : ℕ) (r : k) :
    scaledCoeff A C z hα e (algebraMap k C.R r) = if e = 0 then algebraMap k C.R r else 0 := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toFieldElem_algebraMap, coeff_algebraMap]
  split_ifs with h
  · subst h
    simp
  · simp

theorem scaledCoeff_mul (e : ℕ) (f g : C.R) : scaledCoeff A C z hα e (f * g) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, scaledCoeff A C z hα p.1 f * scaledCoeff A C z hα p.2 g := by
  apply Subtype.ext
  rw [coe_scaledCoeff, toFieldElem_mul, coeff_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_scaledCoeff, coe_scaledCoeff, ← hp, pow_add]
  ring

theorem scaledCoeff_apply_zero (e : ℕ) : scaledCoeff A C z hα e 0 = 0 := by
  have h := scaledCoeff_add A C z hα e 0 0
  rw [add_zero] at h
  simpa using h

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
