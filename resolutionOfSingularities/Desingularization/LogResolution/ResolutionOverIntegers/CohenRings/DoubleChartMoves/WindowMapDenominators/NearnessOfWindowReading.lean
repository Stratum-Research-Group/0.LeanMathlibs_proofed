import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.RigidityOfDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerSpanTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

namespace DistinguishedUntiltNorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.DistinguishedUntiltNorm.untiltNorm_add_le_of_mem_span (V : PerfectCompleteValuation p O) (ξ x y : WittVector p O) (hy : y ∈ Ideal.span {ξ}) :
    untiltNorm V ξ (x + y) ≤ untiltNorm V ξ x := by
  show _ ≤ sInf ((fun c => V.v c) '' {c : O | x ∈ Ideal.span
    ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))})
  refine le_csInf ⟨V.v 1, 1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.mem_span_teichmuller_one ξ x, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.untiltNorm_le_of_mem_span V (Ideal.add_mem _ hd ?_)
  exact Ideal.span_mono (by simp) hy

end DistinguishedUntiltNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.DistinguishedUntiltNorm in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isNearOfWindowReading : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.IsNearOfWindowReading.{u} := by
  intro p _ O _ _ _ Vp n S _ C j₁ j₂ τ₁ τ₂ m I κ ε ψ h1 h2 hD1 hD2 hκ hT hψ hrad hread
  have hπ : Vp.v (∏ i, τ₁ i ^ C.α i) < 1 := h1.2.2
  obtain ⟨c, hc, hci⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.exists_valuation_eq_ballRadius Vp ε
  have hcπ : Vp.v c ≤ Vp.v (∏ i, τ₁ i ^ C.α i) := hc ▸ hrad
  have hψC : ∀ a : WittVector p O, ψ (MvPowerSeries.C a) = a := fun a => ψ.commutes a
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c (lt_of_le_of_lt hcπ hπ) fun s => ?_, ?_⟩
  · obtain ⟨g, hg, hg0⟩ := hκ s
    have hr := hread s g hg
    have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.apply_mem_span_teichmuller_of_constantCoeff_eq_zero Vp (g - MvPowerSeries.C (j₁ s)) (by simp [hg0]) ε ψ hψ c hci
    rw [map_sub, hψC] at hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hm
    have he : j₂ s - j₁ s = b * j₂ (C.definingEquation p) + k * WittVector.teichmuller p c := by
      rw [hb, hk]; ring
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨g, hg, hg0⟩ := hT i
    have hr := hread (C.coord i) _ hg
    rw [map_add, map_mul, hψC, hψC] at hr
    have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.apply_mem_span_teichmuller_of_constantCoeff_eq_zero Vp g hg0 ε ψ hψ c hci
    set ξ := j₂ (C.definingEquation p)
    have he : j₂ (C.coord i) - j₁ (C.coord i) = j₁ (C.logFactor i) * ψ g +
        (j₂ (C.coord i) - (j₁ (C.coord i) + j₁ (C.logFactor i) * ψ g)) := by ring
    have hle : untiltNorm Vp ξ (j₂ (C.coord i) - j₁ (C.coord i)) ≤ untiltNorm Vp ξ (j₁ (C.logFactor i)) * Vp.v c := by
      rw [he]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.DistinguishedUntiltNorm.untiltNorm_add_le_of_mem_span Vp ξ _ _ hr).trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.untiltNorm_mul_le_of_mem_span Vp ξ _ _ c hm)
    by_cases h0 : untiltNorm Vp ξ (j₁ (C.logFactor i)) = 0
    · rw [h0, div_zero]; positivity
    · rw [div_le_iff₀ (pos_iff_ne_zero.mpr h0)]
      calc _ ≤ untiltNorm Vp ξ (j₁ (C.logFactor i)) * Vp.v c := hle
        _ ≤ untiltNorm Vp ξ (j₁ (C.logFactor i)) * Vp.v (∏ i, τ₁ i ^ C.α i) :=
          mul_le_mul_of_nonneg_left hcπ (by positivity)
        _ = _ := mul_comm _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
