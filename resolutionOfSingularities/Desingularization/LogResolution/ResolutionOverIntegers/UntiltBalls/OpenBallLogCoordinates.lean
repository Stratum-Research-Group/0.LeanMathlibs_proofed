import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace LeadingTeichmuller

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric

variable (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V)
include hN

theorem untiltNorm_le_of_mem_span_p {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {(p : WittVector p O)}) :
    untiltNorm V ξ x ≤ untiltNorm V ξ (p : WittVector p O) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [(hN ξ hξ).2.1]
  calc untiltNorm V ξ y * untiltNorm V ξ (p : WittVector p O) ≤ 1 * untiltNorm V ξ (p : WittVector p O) :=
        mul_le_mul_of_nonneg_right ((hN ξ hξ).2.2.2.2.2.1 y) (by positivity)
    _ = _ := one_mul _

theorem untiltNorm_le_max_coeff_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x ≤ max (V.v (x.coeff 0)) (untiltNorm V ξ (p : WittVector p O)) := by
  have h := (hN ξ hξ).2.2.1 (WittVector.teichmuller p (x.coeff 0))
    (x - WittVector.teichmuller p (x.coeff 0))
  rw [add_sub_cancel, (hN ξ hξ).1] at h
  exact h.trans (max_le_max le_rfl (untiltNorm_le_of_mem_span_p V hN hξ (SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span x)))

theorem untiltNorm_lt_one_of_coeff_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O)
    (h : V.v (x.coeff 0) < 1) :
    untiltNorm V ξ x < 1 :=
  (untiltNorm_le_max_coeff_zero V hN hξ x).trans_lt (max_lt h (hN ξ hξ).2.2.2.2.2.2.2.2.2.2)

theorem valuation_coeff_zero_lt_one_of_untiltNorm_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : WittVector p O)
    (h : untiltNorm V ξ z < 1) :
    V.v (z.coeff 0) < 1 := by
  by_contra hc
  have h1 : V.v (z.coeff 0) = 1 := le_antisymm (V.le_one _) (not_lt.1 hc)
  have h2 := untiltNorm_sub_le_max V hN hξ z (z - WittVector.teichmuller p (z.coeff 0))
  rw [sub_sub_cancel, (hN ξ hξ).1, h1] at h2
  have h3 := (untiltNorm_le_of_mem_span_p V hN hξ (SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span z)).trans_lt
    (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  exact absurd (h2.trans_lt (max_lt h h3)) (lt_irrefl 1)

end LeadingTeichmuller

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
