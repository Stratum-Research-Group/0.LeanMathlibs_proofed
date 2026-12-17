import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem normValuation_lt_iff (a b : Ω) : normValuation Ω a < normValuation Ω b ↔ ‖a‖ < ‖b‖ := by
  rw [normValuation_apply, normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm]

theorem normValuation_lt_one_iff (a : Ω) : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem mem_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem norm_le_one_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : ‖y‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hy'
  have h1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have h2 : ‖h‖₊ = 1 := hh
  have h2' : ‖h‖ = 1 := by rw [← coe_nnnorm, h2, NNReal.coe_one]
  rw [norm_div, h2', div_one]
  exact_mod_cast h1

theorem norm_le_one_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) : ‖π f‖ ≤ 1 := by
  have h1 : ‖π f - f‖ < 1 := (normValuation_lt_one_iff _).1 (hπ.1 f)
  have h2 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_ring C f.2
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le h2)

theorem norm_sub_lt_and_norm_apply_eq_boundaryCoord {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (i : Fin C.r) (f : C.R) (hf : (f : Ω) = C.x i) :
    ‖π f - f‖ < ‖(f : Ω)‖ ∧ ‖π f‖ = ‖(f : Ω)‖ := by
  have h1 : ‖π f - f‖ < ‖(f : Ω)‖ := by
    have := (normValuation_lt_iff _ _).1 (hπ.2 i f hf); rw [← hf] at this; exact this
  refine ⟨h1, ?_⟩
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1) |>.trans (max_eq_right h1.le)

section
variable {L : IntermediateField k Ω} (A : FormalFlow L)

theorem coeff_add (e : ℕ) (f g : L) : A.coeff e (f + g) = A.coeff e f + A.coeff e g := by
  simp [FormalFlow.coeff, seriesCoeff, map_add]

theorem coeff_mul (e : ℕ) (f g : L) :
    A.coeff e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff p.1 f * A.coeff p.2 g := by
  simp only [FormalFlow.coeff, seriesCoeff, map_mul, PowerSeries.coeff_mul]
  push_cast
  rfl

theorem coeff_zero_apply (f : L) : A.coeff 0 f = f := by
  simp only [FormalFlow.coeff, seriesCoeff]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

theorem coeff_algebraMap (e : ℕ) (r : k) :
    A.coeff e (algebraMap k L r) = if e = 0 then algebraMap k Ω r else 0 := by
  simp only [FormalFlow.coeff, seriesCoeff]
  rw [AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h <;> simp

theorem coeff_of_toPowerSeries_eq_C (e : ℕ) (f : L) (hf : A.τ f = PowerSeries.C f) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  simp only [FormalFlow.coeff, seriesCoeff, hf, PowerSeries.coeff_C]
  split_ifs <;> simp

end

section
variable {c : Ω}

theorem summable_norm_mul_pow_of_norm_le_one (s : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (hc : ‖c‖ < 1) :
    Summable (fun e => ‖s e * c ^ e‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e => ?_)
    (summable_geometric_of_lt_one (norm_nonneg c) hc)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hs e)

theorem norm_tsum_succ_mul_pow_le (s : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (hc : ‖c‖ < 1) :
    ‖∑' e, s (e + 1) * c ^ (e + 1)‖ ≤ ‖c‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg c) (fun e => ?_)
  rw [norm_mul, norm_pow]
  calc ‖s (e + 1)‖ * ‖c‖ ^ (e + 1) ≤ 1 * ‖c‖ ^ (e + 1) := by
        gcongr; exact hs _
    _ ≤ ‖c‖ := by
        rw [one_mul]; exact pow_le_of_le_one (norm_nonneg _) hc.le (Nat.succ_ne_zero e)

variable [CompleteSpace Ω]

theorem summable_mul_pow_of_norm_le_one (s : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (hc : ‖c‖ < 1) :
    Summable (fun e => s e * c ^ e) :=
  (summable_norm_mul_pow_of_norm_le_one s hs hc).of_norm

theorem tsum_mul_pow_mul_tsum_mul_pow_eq_tsum_antidiagonal (s t : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (ht : ∀ e, ‖t e‖ ≤ 1) (hc : ‖c‖ < 1) :
    (∑' e, s e * c ^ e) * (∑' e, t e * c ^ e) =
      ∑' e, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p.1 * t p.2) * c ^ e := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_mul_pow_of_norm_le_one s hs hc)
    (summable_norm_mul_pow_of_norm_le_one t ht hc)]
  congr 1; ext e
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

end

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
