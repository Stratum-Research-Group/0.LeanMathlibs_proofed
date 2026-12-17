import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ConvergentSeriesSum
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

structure RadiusHypotheses (A : FormalFlow L) (z' : L) : Prop where
  invariant_at_radius : A.IsContractiveOnDisc ‖(z' : Ω)‖₊
  nt : ¬ A.IsTightAt ‖(z' : Ω)‖₊
  nul : ∀ f : L, (f : Ω) ∈ A.Sg → Tendsto (fun e => ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e) atTop (𝓝 0)

theorem norm_apply_of_preservesValuation {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) (f : L) : ‖P f‖ = ‖(f : Ω)‖ := by
  have h : ‖P f‖₊ = ‖(f : Ω)‖₊ := hP f
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) h

variable {A : FormalFlow L} {z' : L}

theorem norm_coeff_mul_norm_pow_le (H : RadiusHypotheses A z') (f : L) (e : ℕ) : ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e ≤ ‖(f : Ω)‖ := by
  have := H.invariant_at_radius f e
  exact_mod_cast this

theorem norm_coeff_mul_norm_pow_lt_of_pos (H : RadiusHypotheses A z') (f : L) (hf : (f : Ω) ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e < ‖(f : Ω)‖ := by
  refine lt_of_le_of_ne (norm_coeff_mul_norm_pow_le H f e) fun heq => H.nt ⟨f, e, he, hf, ?_⟩
  apply NNReal.eq; push_cast; exact heq

theorem coeff_eq_coeff_toPowerSeries (f : L) (e : ℕ) : A.coeff e f = ((PowerSeries.coeff e (A.τ f) : L) : Ω) := rfl

theorem norm_seriesTerm_le {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖) (f : L) (e : ℕ) :
    ‖seriesTerm A P x f e‖ ≤ ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e := by
  rw [seriesTerm, norm_mul, norm_pow, norm_apply_of_preservesValuation hP, ← coeff_eq_coeff_toPowerSeries]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx e) (norm_nonneg _)

theorem termsTendstoZero_of_mem_axisRing (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : (f : Ω) ∈ A.Sg) : TermsTendstoZero A P x f := by
  unfold TermsTendstoZero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_seriesTerm_le hP hx f) (H.nul f hf)

theorem seriesTerm_zero (P : L →ₐ[k] Ω) (x : Ω) (f : L) : seriesTerm A P x f 0 = P f := by
  rw [seriesTerm, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

variable [CompleteSpace Ω]

theorem norm_seriesSum_sub_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hn : TermsTendstoZero A P x f) (hf : (f : Ω) ≠ 0) : ‖seriesSum A P x f - P f‖ < ‖(f : Ω)‖ := by
  have hs := summable_of_tendsto_zero hn
  rw [seriesSum, hs.tsum_eq_zero_add, seriesTerm_zero, add_sub_cancel_left]
  refine norm_tsum_lt_of_tendsto_zero (norm_pos_iff.2 hf) (hn.comp (tendsto_add_atTop_nat 1)) fun e => ?_
  exact lt_of_le_of_lt (norm_seriesTerm_le hP hx f (e + 1)) (norm_coeff_mul_norm_pow_lt_of_pos H f hf (e + 1) (Nat.succ_pos e))

theorem seriesSum_ne_zero (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hn : TermsTendstoZero A P x f) (hf : (f : Ω) ≠ 0) : seriesSum A P x f ≠ 0 := by
  intro h0
  have := norm_seriesSum_sub_lt H hP hx hn hf
  rw [h0, zero_sub, norm_neg, norm_apply_of_preservesValuation hP] at this
  exact lt_irrefl _ this

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
