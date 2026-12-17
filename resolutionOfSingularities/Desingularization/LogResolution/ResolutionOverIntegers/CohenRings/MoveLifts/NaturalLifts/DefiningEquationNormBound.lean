import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DefiningEquationSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u w

namespace TwistedMoveLift

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem untiltNorm_definingEquation_le {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {ξ₀ : WittVector p O}
    (hD : IsDistinguished Vp ξ₀)
    {j₀ j₁ : S →+* WittVector p O} {τ₀ τ₁ : Fin n → O} (h₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j₀ τ₀)
    (h₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j₁ τ₁)
    (hFF : j₀ (C.definingEquation p) ∈ Ideal.span {ξ₀}) {π : ℝ≥0} (hπ₀ : Vp.v (∏ i, τ₀ i ^ C.α i) ≤ π)
    (hπ₁ : Vp.v (∏ i, τ₁ i ^ C.α i) ≤ π) : untiltNorm Vp ξ₀ (j₁ (C.definingEquation p)) ≤ π := by
  obtain ⟨-, hmul, hadd, -, hzero, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ₀ hD
  have e : j₁ (C.definingEquation p) = j₀ (C.definingEquation p) + (j₀ (∏ i, C.coord i ^ C.α i) * j₀ C.g - j₁ (∏ i, C.coord i ^ C.α i) * j₁ C.g) := by
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_mul, map_natCast]; ring
  have h0 : untiltNorm Vp ξ₀ (j₀ (C.definingEquation p)) = 0 := (hzero _).2 hFF
  have hA : untiltNorm Vp ξ₀ (j₀ (∏ i, C.coord i ^ C.α i) * j₀ C.g) ≤ π := by
    rw [hmul, untiltNorm_map_prod_coord_pow hD C h₀]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hπ₀
  have hB : untiltNorm Vp ξ₀ (j₁ (∏ i, C.coord i ^ C.α i) * j₁ C.g) ≤ π := by
    rw [hmul, untiltNorm_map_prod_coord_pow hD C h₁]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans hπ₁
  rw [e]
  refine (hadd _ _).trans (max_le (by rw [h0]; exact zero_le) ?_)
  rw [sub_eq_add_neg]
  refine (hadd _ _).trans (max_le hA ?_)
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hD]; exact hB

theorem untiltNorm_sub_le_of_sub_teichmuller_mem_span {ξ₀ ξ₁ : WittVector p O} (hD₀ : IsDistinguished Vp ξ₀) (hD₁ : IsDistinguished Vp ξ₁) {g₀ g₁ : WittVector p O}
    {b m : O} {w : WittVector p O}
    (hw : IsUnit w) (hg₁ : g₁ = WittVector.teichmuller p m * w)
    (h₀ : g₀ - WittVector.teichmuller p b ∈ Ideal.span {ξ₀})
    (h₁ : g₁ - WittVector.teichmuller p b ∈ Ideal.span {ξ₁})
    {π : ℝ≥0} (hξ : untiltNorm Vp ξ₀ ξ₁ ≤ π) : untiltNorm Vp ξ₀ (g₀ - g₁) ≤ π * untiltNorm Vp ξ₀ g₁ := by
  obtain ⟨hTm, hmul, -, -, hzero, hle1, hcong, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ₀ hD₀
  obtain ⟨hTm₁, hmul₁, -, -, hzero₁, -, hcong₁, -, -, hunit₁, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ₁ hD₁
  have e1 : untiltNorm Vp ξ₀ (g₀ - g₁) = untiltNorm Vp ξ₀ (WittVector.teichmuller p b - g₁) :=
    hcong _ _ (by
      rw [show g₀ - g₁ - (WittVector.teichmuller p b - g₁) = g₀ - WittVector.teichmuller p b by ring]
      exact h₀)
  have hg : untiltNorm Vp ξ₀ g₁ = Vp.v m := by rw [hg₁, hmul, hTm, hunit w hw, mul_one]
  rw [e1, hg]
  by_cases hm : Vp.v m = 0
  · have hm0 : m = 0 := Vp.eq_zero _ hm
    rw [hm0, WittVector.teichmuller_zero, zero_mul] at hg₁
    rw [hg₁, zero_sub, neg_mem_iff] at h₁
    have hb : Vp.v b = 0 := by rw [← hTm₁]; exact (hzero₁ _).2 h₁
    rw [Vp.eq_zero _ hb, WittVector.teichmuller_zero, hg₁, sub_zero, (hzero _).2 (Ideal.zero_mem _)]
    exact zero_le
  · have hvb : Vp.v b = Vp.v m := by
      have := hcong₁ _ _ h₁
      rw [hg₁, hmul₁, hTm₁, hunit₁ w hw, mul_one, hTm₁] at this
      exact this.symm
    obtain ⟨u₀, hu₀⟩ := Vp.dvd_of_le b m hvb.le
    have hd : g₁ - WittVector.teichmuller p b
        = WittVector.teichmuller p m * (w - WittVector.teichmuller p u₀) := by
      rw [hg₁, hu₀, map_mul]; ring
    have hz : w - WittVector.teichmuller p u₀ ∈ Ideal.span {ξ₁} := by
      rw [← hzero₁]
      have h0 := (hzero₁ _).2 h₁
      rw [hd, hmul₁, hTm₁] at h0
      exact (mul_eq_zero.1 h0).resolve_left hm
    obtain ⟨z, hzz⟩ := Ideal.mem_span_singleton.1 hz
    have hd' : WittVector.teichmuller p b - g₁ = -(WittVector.teichmuller p m * ξ₁ * z) := by
      rw [← neg_sub, hd, hzz]; ring
    rw [hd', Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hD₀, hmul, hmul, hTm, mul_comm π]
    calc Vp.v m * untiltNorm Vp ξ₀ ξ₁ * untiltNorm Vp ξ₀ z ≤ Vp.v m * π * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hξ zero_le) (hle1 _) zero_le zero_le
      _ = Vp.v m * π := mul_one _

end

end TwistedMoveLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
