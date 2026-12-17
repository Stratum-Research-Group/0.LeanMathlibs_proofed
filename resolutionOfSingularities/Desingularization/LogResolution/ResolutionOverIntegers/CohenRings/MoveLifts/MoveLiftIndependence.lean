import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftAdditivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.moveIndependentOfLiftAndModulus {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus V nB SB := by
  intro hac CB N l j j₂ jβ jβ₂ τ τ₂ β β₂ ϖ g hN hj hj₂ hjj _ hββ hϖ hm hm₂ _ hD₂
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j τ hj
  have hF₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₂ τ₂ hj₂
  have hπ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.v_prod_pow_eq_of_isLift V CB j j₂ τ τ₂ hj hj₂ hjj
  have hL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift V CB N hN j jβ τ β hj hm
  have hL₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift V CB N hN j₂ jβ₂ τ₂ β₂ hj₂ hm₂
  have hdv := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.chartDistance_le_of_isMoveLift V CB N j₂ jβ₂ τ₂ β₂ hj₂ hm₂ hD₂
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  obtain ⟨W₁, hW₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB 1 jβ₂ τ₂ hL₂
  have hτ0 : ∀ i ∈ CB.xs, V.v (τ i) ≠ 0 := by
    intro i hi h0
    apply hj.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := CB.α_pos i hi; omega)
  set πP := ∏ i, τ i ^ CB.α i with hπdef
  set B : ℝ≥0 := V.v πP ^ (N + 1) with hB
  set νn : Fin nB → ℝ≥0 := fun i => if i ∈ CB.xs then V.v (τ i) else 1 with hνn
  have hνpos : ∀ i, 0 < νn i := by
    intro i
    simp only [hνn]
    split_ifs with hi
    · exact pos_iff_ne_zero.2 (hτ0 i hi)
    · exact one_pos
  obtain ⟨hTm, hmul, hadd, -, hzero, hle1, hcong, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD₂
  have hspan : Ideal.span {j₂ (CB.definingEquation p)} = Ideal.span {j (CB.definingEquation p)} := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hjj (CB.definingEquation p))
    have he : j₂ (CB.definingEquation p) = j (CB.definingEquation p) * (1 + r) := by linear_combination -hr
    rw [he]
    exact Ideal.span_singleton_mul_right_unit (isUnitOfDistinguishedDvd V _ _ _ hF hF₂ he) _
  rw [hπ] at hdv
  have hπlt : V.v πP < 1 := hj.2.2
  have hdvlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₂ jβ₂ < 1 := lt_of_le_of_lt hdv (pow_lt_one₀ zero_le hπlt (by omega))
  have hb1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltNormLeBoundaryValueMulDist V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hac CB j₂ jβ₂ τ₂ τ₂ hj₂ hL₂ hm₂.1 hdvlt
  rw [hπ] at hb1
  have hFF : untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.definingEquation p)) ≤ B := by
    refine hb1.trans ?_
    rw [hB, pow_succ']
    exact mul_le_mul_of_nonneg_left hdv zero_le
  have hK : ∀ x ∈ Ideal.span {j (CB.definingEquation p)}, untiltNorm V (jβ₂ (CB.definingEquation p)) x ≤ B := by
    intro x hx
    rw [← hspan] at hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [hmul]
    exact (mul_le_of_le_one_left zero_le (hle1 _)).trans hFF
  have hden : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (jβ (CB.logFactor i)) = νn i := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.untiltNorm_logFactor V CB jβ τ hL _ hD₂
  have hjν : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j (CB.logFactor i)) = νn i := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.untiltNorm_logFactor V CB j τ hj _ hD₂
  have htd : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.coord i) - j (CB.coord i)) ≤ B * νn i := by
    intro i
    simp only [hνn]
    split_ifs with hi
    · obtain ⟨d, hd, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.exists_sub_coord_eq_teichmuller_mul V CB j j₂ τ τ₂ hj hj₂ hjj i hi
      rw [he, hmul, hTm, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hK d hd) zero_le
    · rw [mul_one]; exact hK _ (hjj _)
  have hνd : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.logFactor i) - j (CB.logFactor i)) ≤ B * νn i := by
    intro i
    by_cases hi : i ∈ CB.xs
    · have e : CB.logFactor i = CB.coord i := by unfold StrictLogChart.logFactor; rw [if_pos hi]
      rw [e]; exact htd i
    · have e : CB.logFactor i = 1 := by unfold StrictLogChart.logFactor; rw [if_neg hi]
      rw [e, map_one, map_one, sub_self, (hzero 0).2 (Ideal.zero_mem _)]; exact zero_le
  have hX : untiltNorm V (jβ₂ (CB.definingEquation p)) (j (∏ l, CB.coord l ^ (N * CB.α l))) = V.v πP ^ N := by
    rw [hW, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow]
  have hXd : untiltNorm V (jβ₂ (CB.definingEquation p))
      (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j (∏ l, CB.coord l ^ (N * CB.α l))) ≤ B := hK _ (hjj _)
  have hp : untiltNorm V (jβ₂ (CB.definingEquation p)) (p : WittVector p O) ≤ V.v πP := by
    have hx : (∏ l, CB.coord l ^ (1 * CB.α l)) = ∏ l, CB.coord l ^ CB.α l := by simp only [one_mul]
    rw [hx, pow_one] at hW₁
    have hpe : (p : WittVector p O) = jβ₂ (CB.definingEquation p) + jβ₂ (∏ l, CB.coord l ^ CB.α l) * jβ₂ CB.g := by
      rw [StrictLogChart.definingEquation, StrictLogChart.monomial]; rw [map_sub, map_mul, map_natCast]; ring
    rw [hcong (p : WittVector p O) (jβ₂ (∏ l, CB.coord l ^ CB.α l) * jβ₂ CB.g)
      (by rw [hpe, add_sub_cancel_right]; exact Ideal.mem_span_singleton_self _),
      hmul, hW₁, hmul, hTm, hunit _ W₁.isUnit, mul_one, hπ]
    exact mul_le_of_le_one_right zero_le (hle1 _)
  have hβd : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (WittVector.teichmuller p (β₂ i) - WittVector.teichmuller p (β i))
      ≤ V.v πP := by
    intro i
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.teichmuller_sub_sub_mem_span_p (p := p) (β₂ i) (β i))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hββ i)
    have he : WittVector.teichmuller p (β₂ i) - WittVector.teichmuller p (β i) =
        WittVector.teichmuller p (c * ϖ) + z * (p : WittVector p O) := by
      rw [hz, hc]; ring
    rw [he, map_mul]
    refine (hadd _ _).trans (max_le ?_ ?_)
    · rw [hmul, hTm, hTm, ← hϖ]; exact mul_le_of_le_one_left zero_le (V.le_one _)
    · rw [hmul]; exact (mul_le_of_le_one_left zero_le (hle1 _)).trans hp
  have hnum : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (jβ₂ (CB.coord i) - jβ (CB.coord i)) ≤ B * νn i := by
    intro i
    have hid : jβ₂ (CB.coord i) - jβ (CB.coord i) =
        (j₂ (CB.coord i) - j (CB.coord i)) +
        (j₂ (CB.logFactor i) - j (CB.logFactor i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β₂ i) +
        j (CB.logFactor i) * (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j (∏ l, CB.coord l ^ (N * CB.α l))) *
          WittVector.teichmuller p (β₂ i) +
        j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l)) *
          (WittVector.teichmuller p (β₂ i) - WittVector.teichmuller p (β i)) := by
      rw [hm₂.2 i, hm.2 i]; ring
    have h2 : untiltNorm V (jβ₂ (CB.definingEquation p)) ((j₂ (CB.logFactor i) - j (CB.logFactor i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) *
        WittVector.teichmuller p (β₂ i)) ≤ B * νn i := by
      rw [hmul, hmul]
      exact (mul_le_of_le_one_right zero_le (hle1 _)).trans
        ((mul_le_of_le_one_right zero_le (hle1 _)).trans (hνd i))
    have h3 : untiltNorm V (jβ₂ (CB.definingEquation p)) (j (CB.logFactor i) *
        (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j (∏ l, CB.coord l ^ (N * CB.α l))) *
        WittVector.teichmuller p (β₂ i)) ≤ B * νn i := by
      rw [hmul, hmul, hjν i]
      refine (mul_le_of_le_one_right zero_le (hle1 _)).trans ?_
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hXd zero_le
    have h4 : untiltNorm V (jβ₂ (CB.definingEquation p)) (j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l)) *
        (WittVector.teichmuller p (β₂ i) - WittVector.teichmuller p (β i))) ≤ B * νn i := by
      rw [hmul, hmul, hjν i, hX]
      calc νn i * V.v πP ^ N * untiltNorm V (jβ₂ (CB.definingEquation p))
            (WittVector.teichmuller p (β₂ i) - WittVector.teichmuller p (β i))
          ≤ νn i * V.v πP ^ N * V.v πP := mul_le_mul_of_nonneg_left (hβd i) zero_le
        _ = B * νn i := by rw [hB, pow_succ]; ring
    rw [hid]
    exact (hadd _ _).trans (max_le ((hadd _ _).trans (max_le ((hadd _ _).trans
      (max_le (htd i) h2)) h3)) h4)
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB jβ jβ₂ := by
    have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j j₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span 0 (by rw [map_zero]; exact zero_lt_one) fun s =>
      Ideal.span_mono (by simp) (hspan.symm ▸ hjj s)
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm hF (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB jβ τ hL) hm.1)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftAdditive.isNear_trans h2 hm₂.1)
  refine ⟨hsc, ?_, fun a => ?_⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    rw [hden i]
    exact (div_le_iff₀ (hνpos i)).2 (hnum i)
  · rw [sub_self, (hzero 0).2 (Ideal.zero_mem _)]; exact zero_le

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
