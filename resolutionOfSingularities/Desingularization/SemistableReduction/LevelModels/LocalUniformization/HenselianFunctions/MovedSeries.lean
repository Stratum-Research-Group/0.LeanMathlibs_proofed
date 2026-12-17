import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ScaledCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : FlowCoeffsIntegral A C (z : Ω)) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {c : Ω}

noncomputable def movedSeries (f : C.R) : Ω := ∑' e, π (scaledCoeff A C z hα e f) * c ^ e

theorem summable_scaledCoeff_mul_pow (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : Summable (fun e => π (scaledCoeff A C z hα e f) * c ^ e) :=
  summable_mul_pow_of_norm_le_one _ (fun _ => norm_le_one_of_isInUnitBall C hπ _) hc

theorem movedSeries_eq_of_scaledCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledCoeff A C z hα e f = 0) :
    movedSeries A C z hα (π := π) (c := c) f = π f := by
  unfold movedSeries
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, map_zero, zero_mul]), scaledCoeff_zero_apply, pow_zero, mul_one]

noncomputable def movedPointHom (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω where
  toFun := movedSeries A C z hα (π := π) (c := c)
  map_one' := by
    have h1 := movedSeries_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 1 (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1, map_one]
  map_mul' := fun f g => by
    simp only [movedSeries]
    rw [tsum_mul_pow_mul_tsum_mul_pow_eq_tsum_antidiagonal _ _ (fun e => norm_le_one_of_isInUnitBall C hπ _) (fun e => norm_le_one_of_isInUnitBall C hπ _) hc]
    congr 1; ext e; rw [scaledCoeff_mul, map_sum]; simp only [map_mul]
  map_zero' := by
    have h1 := movedSeries_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) 0 (fun e _ => scaledCoeff_apply_zero A C z hα e)
    rw [h1, map_zero]
  map_add' := fun f g => by
    simp only [movedSeries]
    rw [← (summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_add (summable_scaledCoeff_mul_pow A C z hα hπ hc g)]
    congr 1; ext e; rw [scaledCoeff_add, map_add, add_mul]
  commutes' := fun r => by
    have h1 := movedSeries_eq_of_scaledCoeff_eq_zero A C z hα (π := π) (c := c) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show movedSeries A C z hα (π := π) (c := c) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) = _
    rw [h1, AlgHom.commutes]

theorem movedPointHom_apply (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : movedPointHom A C z hα hπ hc f = movedSeries A C z hα (π := π) (c := c) f := rfl

theorem movedSeries_sub_eq_tsum (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : movedSeries A C z hα (π := π) (c := c) f - π f =
    ∑' e, π (scaledCoeff A C z hα (e + 1) f) * c ^ (e + 1) := by
  unfold movedSeries
  rw [(summable_scaledCoeff_mul_pow A C z hα hπ hc f).tsum_eq_zero_add, scaledCoeff_zero_apply, pow_zero, mul_one]
  ring

theorem norm_movedSeries_sub_le (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (f : C.R) : ‖movedSeries A C z hα (π := π) (c := c) f - π f‖ ≤ ‖c‖ := by
  rw [movedSeries_sub_eq_tsum A C z hα hπ hc]
  exact norm_tsum_succ_mul_pow_le (fun e => π (scaledCoeff A C z hα e f)) (fun e => norm_le_one_of_isInUnitBall C hπ _) hc

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
