import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerAdicCompleteness
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerAdicCompleteness.coeff_mem_span_pow_of_mem_pow (ϖ : O) (N : ℕ) (x : WittVector p O)
    (hx : x ∈ Ideal.span ({(p : WittVector p O), teichmuller p ϖ} : Set (WittVector p O)) ^ (N + N))
    (i : ℕ) (hi : i < N) : x.coeff i ∈ Ideal.span {ϖ ^ N} := by
  rw [Ideal.span_insert] at hx
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow hx)
  obtain ⟨c, hc⟩ := (mem_span_singleton_pow_iff_pow_dvd _ u N).1 hu
  obtain ⟨d, hd⟩ := (mem_span_singleton_pow_iff_pow_dvd _ w N).1 hw
  have e : map (Ideal.Quotient.mk (Ideal.span {ϖ ^ N})) x =
      map (Ideal.Quotient.mk (Ideal.span {ϖ ^ N})) (c * (p : WittVector p O) ^ N) := by
    rw [← huw, hc, hd, ← map_pow (teichmuller p), mul_comm c, map_add,
      map_mul (map (Ideal.Quotient.mk (Ideal.span {ϖ ^ N}))) (teichmuller p (ϖ ^ N)) d,
      map_teichmuller, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      teichmuller_zero, zero_mul, add_zero]
  have e2 := congrArg (fun z => z.coeff i) e
  simp only [map_coeff] at e2
  rw [← Ideal.Quotient.eq_zero_iff_mem, e2, mul_pow_charP_coeff_zero _ hi, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerAdicCompleteness.isAdicComplete_span_p_teichmuller (V : PerfectCompleteValuation p O) (hA : WittIsAdicComplete V) (ϖ : O) (h0 : ϖ ≠ 0) (h1 : V.v ϖ < 1) :
    IsAdicComplete (Ideal.span ({(p : WittVector p O), teichmuller p ϖ} : Set (WittVector p O)))
      (WittVector p O) := by
  have hO := V.complete ϖ h0 h1
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ?_ }
  · ext i
    rw [zero_coeff]
    apply hO.toIsHausdorff.haus
    intro k
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero, mem_span_singleton_pow_iff_pow_dvd]
    have hxN := (smodEq_pow_smul_top_iff_sub_mem _ _ _ _).1 (hx ((k + i + 1) + (k + i + 1)))
    rw [sub_zero] at hxN
    have h := coeff_mem_span_pow_of_mem_pow ϖ (k + i + 1) x hxN i (by omega)
    rw [Ideal.mem_span_singleton] at h
    exact (pow_dvd_pow ϖ (by omega)).trans h
  · exact isPrecomplete_span_pair _ _ (isAdicCompleteIdealSpanP (p := p) (k := O)).toIsPrecomplete
      (hA ϖ h0 h1).toIsPrecomplete

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerAdicCompleteness
