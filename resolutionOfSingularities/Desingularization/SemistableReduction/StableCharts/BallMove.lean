import Desingularization.SemistableReduction.StableCharts.ScaledCoeff
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsInChart A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

noncomputable def moveApply (f : C.R) : Ω := ∑' e, π (scaledCoeff A C z hα e f) * c ^ e

theorem summable_scaledCoeff_mul_pow (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : Summable (fun e => π (scaledCoeff A C z hα e f) * c ^ e) :=
  summable_mul_pow_of_norm_le_one _ (fun _ => norm_apply_le_one_of_inUnitBall C hπ _) hc

theorem moveApply_eq_of_scaledCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledCoeff A C z hα e f = 0) :
    moveApply A C z hα (π := π) (c := c) f = π f := by
  unfold moveApply
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, map_zero, zero_mul]), scaledCoeff_zero, pow_zero, mul_one]

noncomputable def moveAlgHom (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) : C.R →ₐ[k] Ω where
  toFun := moveApply A C z hα (π := π) (c := c)
  map_one' := by
    have h1 := moveApply_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 1 (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1, map_one]
  map_mul' := fun f g => by
    simp only [moveApply]
    rw [tsum_mul_pow_mul_tsum_eq_tsum_antidiagonal _ _ (fun e => norm_apply_le_one_of_inUnitBall C hπ _) (fun e => norm_apply_le_one_of_inUnitBall C hπ _) hc]
    congr 1; ext e; rw [scaledCoeff_mul, map_sum]; simp only [map_mul]
  map_zero' := by
    have h1 := moveApply_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 0 (fun e _ => scaledCoeff_apply_zero A C z hα e)
    rw [h1, map_zero]
  map_add' := fun f g => by
    simp only [moveApply]
    rw [← (summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_add (summable_scaledCoeff_mul_pow A C z hα hπ hc g)]
    congr 1; ext e; rw [scaledCoeff_add, map_add, add_mul]
  commutes' := fun r => by
    have h1 := moveApply_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) (algebraMap k C.R r) (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show moveApply A C z hα (π := π) (c := c) (algebraMap k C.R r) = _
    rw [h1, AlgHom.commutes]

theorem moveAlgHom_apply (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : moveAlgHom A C z hα hπ hc f = moveApply A C z hα (π := π) (c := c) f := rfl

theorem moveApply_sub_eq_tsum (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : moveApply A C z hα (π := π) (c := c) f - π f =
    ∑' e, π (scaledCoeff A C z hα (e + 1) f) * c ^ (e + 1) := by
  unfold moveApply
  rw [(summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_eq_zero_add, scaledCoeff_zero, pow_zero, mul_one]
  ring

theorem norm_moveApply_sub_le (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : ‖moveApply A C z hα (π := π) (c := c) f - π f‖ ≤ ‖c‖ := by
  rw [moveApply_sub_eq_tsum A C z hα hπ hc]
  exact norm_tsum_succ_mul_pow_le (fun e => π (scaledCoeff A C z hα e f)) (fun e => norm_apply_le_one_of_inUnitBall C hπ _) hc

end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
