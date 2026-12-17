import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartCriteria
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem normValuation_lt_one_iff (a : Ω) : normValuation Ω a < 1 ↔ ‖a‖ < 1 := by
  rw [normValuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem norm_le_one_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : ‖y‖ ≤ 1 := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, _, hh, rfl⟩ := hy'
  have h1 : ‖g‖₊ ≤ 1 := hB.2.1 g hg
  have h2 : ‖h‖₊ = 1 := hh
  have h2' : ‖h‖ = 1 := by rw [← coe_nnnorm, h2, NNReal.coe_one]
  rw [norm_div, h2', div_one]
  exact_mod_cast h1

theorem norm_sub_lt_one_of_isInUnitBall {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (hπ : IsInUnitBall S x π) (f : S) : ‖π f - f‖ < 1 := by
  obtain ⟨θ, h1, h2⟩ := hπ.1
  exact lt_of_le_of_lt (h2 f) h1

theorem isInUnitBall_val {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : IsInUnitBall C.R C.x C.R.val :=
  ⟨⟨0, zero_lt_one, fun f => by simp⟩, fun i f hf => by
    rw [show C.R.val f = (f : Ω) from rfl, sub_self, norm_zero]; exact norm_pos_iff.2 (C.valIndep.1 i)⟩

theorem norm_apply_le_one_of_isInUnitBall {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : IsInUnitBall C.R C.x π) (f : C.R) : ‖π f‖ ≤ 1 := by
  have h1 : ‖π f - f‖ < 1 := norm_sub_lt_one_of_isInUnitBall hπ f
  have h2 : ‖(f : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C f.2
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le h2)

theorem norm_sub_lt_and_norm_eq_of_monomialCoords {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : IsInUnitBall C.R C.x π) (i : Fin C.r) (f : C.R) (hf : (f : Ω) = C.x i) :
    ‖π f - f‖ < ‖(f : Ω)‖ ∧ ‖π f‖ = ‖(f : Ω)‖ := by
  have h1 : ‖π f - f‖ < ‖(f : Ω)‖ := by
    have := hπ.2 i f hf; rw [← hf] at this; exact this
  refine ⟨h1, ?_⟩
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1) |>.trans (max_eq_right h1.le)

section
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L)

theorem coeff_add (e : ℕ) (f g : L) : A.coeff e (f + g) = A.coeff e f + A.coeff e g := by
  simp [PowerSeriesFlow.coeff, expansionCoeff, map_add]

theorem coeff_mul (e : ℕ) (f g : L) :
    A.coeff e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, A.coeff p.1 f * A.coeff p.2 g := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, map_mul, PowerSeries.coeff_mul]
  push_cast
  rfl

theorem coeff_zero_eq_self (f : L) : A.coeff 0 f = f := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

theorem coeff_algebraMap (e : ℕ) (r : k) :
    A.coeff e (algebraMap k L r) = if e = 0 then algebraMap k Ω r else 0 := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff]
  rw [AlgHom.commutes]
  rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h <;> simp

theorem coeff_of_eq_C (e : ℕ) (f : L) (hf : A.τ f = PowerSeries.C f) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, hf, PowerSeries.coeff_C]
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

theorem norm_tsum_tail_le (s : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (hc : ‖c‖ < 1) :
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

theorem tsum_mul_tsum_eq_tsum_antidiagonal (s t : ℕ → Ω) (hs : ∀ e, ‖s e‖ ≤ 1) (ht : ∀ e, ‖t e‖ ≤ 1) (hc : ‖c‖ < 1) :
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

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
