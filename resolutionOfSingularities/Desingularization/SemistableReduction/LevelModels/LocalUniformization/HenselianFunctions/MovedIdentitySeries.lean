import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ScaledCoefficientsTendToZero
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

theorem nonarchimedeanRing : NonarchimedeanRing Ω := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩

theorem summable_mul_pow_of_tendsToZero (s : ℕ → Ω) (hs : TendsToZero s) (c : Ω) (hc : ‖c‖ ≤ 1) :
    Summable (fun e => s e * c ^ e) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
  refine ⟨N, fun e he => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  calc ‖s e‖ * ‖c‖ ^ e ≤ ‖s e‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hc
    _ ≤ ε / 2 := by rw [mul_one]; exact hN e he
    _ < ε := by linarith

theorem tsum_mul_pow_mul_tsum_eq_tsum_sum_antidiagonal (s t : ℕ → Ω) (hs : TendsToZero s) (ht : TendsToZero t) (c : Ω) (hc : ‖c‖ ≤ 1) :
    (∑' e, s e * c ^ e) * (∑' e, t e * c ^ e) =
      ∑' e, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p.1 * t p.2) * c ^ e := by
  have := nonarchimedeanRing (Ω := Ω)
  have hf := summable_mul_pow_of_tendsToZero s hs c hc
  have hg := summable_mul_pow_of_tendsToZero t ht c hc
  have hfg := hf.mul_of_nonarchimedean hg
  have h := hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg
  rw [h]
  congr 1; ext e
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : FlowCoeffsIntegral A C (z : Ω)) {c : Ω}

noncomputable def movedIdentitySeries (f : C.R) : Ω := ∑' e, (scaledCoeff A C z hα e f : Ω) * c ^ e

theorem movedIdentitySeries_eq_self_of_scaledCoeff_eq_zero (f : C.R) (h : ∀ e, e ≠ 0 → scaledCoeff A C z hα e f = 0) :
    movedIdentitySeries A C z hα (c := c) f = f := by
  unfold movedIdentitySeries
  rw [tsum_eq_single 0 (fun e he => by rw [h e he, Subalgebra.coe_zero, zero_mul]), scaledCoeff_zero_apply,
    pow_zero, mul_one]

noncomputable def movedIdentityHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1) :
    C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω where
  toFun := movedIdentitySeries A C z hα (c := c)
  map_one' := by
    have h1 := movedIdentitySeries_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) 1 (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e 1
      rw [map_one, if_neg he] at this; exact this)
    rw [h1]; rfl
  map_mul' := fun f g => by
    simp only [movedIdentitySeries]
    rw [tsum_mul_pow_mul_tsum_eq_tsum_sum_antidiagonal _ _ (hnull f) (hnull g) c hc]
    congr 1; ext e; rw [scaledCoeff_mul]; push_cast; rfl
  map_zero' := by
    have h1 := movedIdentitySeries_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) 0 (fun e _ => scaledCoeff_apply_zero A C z hα e)
    rw [h1]; rfl
  map_add' := fun f g => by
    simp only [movedIdentitySeries]
    rw [← (summable_mul_pow_of_tendsToZero _ (hnull f) c hc).tsum_add (summable_mul_pow_of_tendsToZero _ (hnull g) c hc)]
    congr 1; ext e; rw [scaledCoeff_add, Subalgebra.coe_add, add_mul]
  commutes' := fun r => by
    have h1 := movedIdentitySeries_eq_self_of_scaledCoeff_eq_zero A C z hα (c := c) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) (fun e he => by
      have := scaledCoeff_algebraMap A C z hα e r
      rw [if_neg he] at this; exact this)
    show movedIdentitySeries A C z hα (c := c) (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R r) = _
    rw [h1]; rfl

theorem movedIdentityHom_apply (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1)
    (f : C.R) :
    movedIdentityHom A C z hα hnull hc f = movedIdentitySeries A C z hα (c := c) f := rfl

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
