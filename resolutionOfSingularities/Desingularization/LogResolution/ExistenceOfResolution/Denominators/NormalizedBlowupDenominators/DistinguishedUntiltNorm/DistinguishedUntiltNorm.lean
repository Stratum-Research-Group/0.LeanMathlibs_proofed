import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.WindowMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.DistinguishedUntiltNorm
section

open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.untiltNorm_add_le_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ x y : WittVector p O) (hy : y ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (x + y) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  show _ ≤ sInf ((fun c => V.v c) '' {c : O | x ∈ Ideal.span
    ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))})
  refine le_csInf ⟨V.v 1, 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_pair_one ξ x, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.untiltNorm_le_of_mem_span V (Ideal.add_mem _ hd ?_)
  exact Ideal.span_mono (by simp) hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.v_constantCoeff_lt_one_of_isDistinguished (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    V.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  have hp : WittVector.constantCoeff (p : WittVector p O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  rw [map_add, map_mul, hp, zero_mul, add_zero]
  simpa [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] using ha

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.isNearOfWindowReading : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsNearOfWindowReading.{u} := by
  intro p _ O _ _ _ Vp n S _ C j₁ j₂ τ₁ τ₂ m I κ ε ψ h1 h2 hD1 hD2 hκ hT hψ hrad hread
  have hπ : Vp.v (∏ i, τ₁ i ^ C.α i) < 1 := h1.2.2
  obtain ⟨c, hc, hci⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius Vp ε
  have hcπ : Vp.v c ≤ Vp.v (∏ i, τ₁ i ^ C.α i) := hc ▸ hrad
  have hψC : ∀ a : WittVector p O, ψ (MvPowerSeries.C a) = a := fun a => ψ.commutes a
  refine ⟨?_, ?_⟩
  · intro s
    obtain ⟨g, hg, hg0⟩ := hκ s
    have hr := hread s g hg
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint Vp (g - MvPowerSeries.C (j₁ s)) (by simp [hg0]) ε ψ hψ c hci
    rw [map_sub, hψC] at hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hm
    have he : j₂ s - j₁ s = b * j₂ (C.equation p) + k * WittVector.teichmuller p c := by
      rw [hb, hk]; ring
    rw [he, map_add, map_mul, map_mul]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc Vp.v (WittVector.constantCoeff b) * Vp.v (WittVector.constantCoeff (j₂ (C.equation p)))
          ≤ 1 * Vp.v (WittVector.constantCoeff (j₂ (C.equation p))) := mul_le_mul_of_nonneg_right (Vp.le_one _) (by positivity)
        _ < 1 := by rw [one_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.v_constantCoeff_lt_one_of_isDistinguished Vp _ hD2
    · rw [map_mul]
      calc Vp.v (WittVector.constantCoeff k) * Vp.v (WittVector.constantCoeff (WittVector.teichmuller p c))
          ≤ 1 * Vp.v c := by
            simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
            exact mul_le_mul_of_nonneg_right (Vp.le_one _) (by positivity)
        _ < 1 := by rw [one_mul]; exact lt_of_le_of_lt hcπ hπ
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨g, hg, hg0⟩ := hT i
    have hr := hread (C.coord i) _ hg
    rw [map_add, map_mul, hψC, hψC] at hr
    have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint Vp g hg0 ε ψ hψ c hci
    set ξ := j₂ (C.equation p)
    have he : j₂ (C.coord i) - j₁ (C.coord i) = j₁ (C.logCoordOrOne i) * ψ g +
        (j₂ (C.coord i) - (j₁ (C.coord i) + j₁ (C.logCoordOrOne i) * ψ g)) := by ring
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₂ (C.coord i) - j₁ (C.coord i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₁ (C.logCoordOrOne i)) * Vp.v c := by
      rw [he]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.untiltNorm_add_le_of_mem_span Vp ξ _ _ hr).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.untiltNorm_mul_le Vp ξ _ _ c hm)
    by_cases h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₁ (C.logCoordOrOne i)) = 0
    · rw [h0, div_zero]; positivity
    · rw [div_le_iff₀ (pos_iff_ne_zero.mpr h0)]
      calc _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₁ (C.logCoordOrOne i)) * Vp.v c := hle
        _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j₁ (C.logCoordOrOne i)) * Vp.v (∏ i, τ₁ i ^ C.α i) := mul_le_mul_of_nonneg_left hcπ (by positivity)
        _ = _ := mul_comm _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.DistinguishedUntiltNorm.DistinguishedUntiltNorm
