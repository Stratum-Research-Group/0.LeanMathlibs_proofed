import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u w'

namespace UntiltChange

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_teichmuller_mul_le_of_change_untilt (V : PerfectCompleteValuation p O) (ξ ξ' : WittVector p O) (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (B : ℝ≥0) (c : O)
    (d : WittVector p O)
    (hc : V.v c ≠ 0) (hx : untiltNorm V ξ (WittVector.teichmuller p c * d) ≤ B * V.v c) (hξξ : untiltNorm V ξ ξ' ≤ B) :
    untiltNorm V ξ' (WittVector.teichmuller p c * d) ≤ B * V.v c := by
  obtain ⟨hTm, hmul, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨hTm', hmul', -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ'
  have hu := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V ξ' ξ hξ' hξ).2 d
  rw [hmul, hTm, mul_comm B] at hx
  rw [hmul', hTm', mul_comm B]
  have hd : untiltNorm V ξ d ≤ B := le_of_mul_le_mul_left hx (pos_iff_ne_zero.2 hc)
  exact mul_le_mul_of_nonneg_left (hu.trans (max_le hd hξξ)) zero_le

theorem untiltNorm_le_of_mem_span (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (B : ℝ≥0) (s : Set (WittVector p O))
    (h : ∀ x ∈ s, untiltNorm V ξ x ≤ B) : ∀ x ∈ Ideal.span s, untiltNorm V ξ x ≤ B := by
  obtain ⟨-, hmul, hadd, -, hzero, hle1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [(hzero 0).2 (Ideal.zero_mem _)]; exact zero_le
  | add x y _ _ hx hy => exact (hadd x y).trans (max_le hx hy)
  | smul a x _ hx => rw [smul_eq_mul, hmul]; exact (mul_le_of_le_one_left zero_le (hle1 a)).trans hx

theorem map_sub_map_prod_pow_mem_span_coord_sub {nB : ℕ} {SB : Type w'} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB)
    (j₁ j₂ : SB →+* WittVector p O) (N : ℕ) :
    j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l)) ∈
      Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l)) := by
  have h : ∀ l, Ideal.Quotient.mk (Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l))) (j₂ (CB.coord l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l))) (j₁ (CB.coord l)) :=
    fun l => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨l, rfl⟩)
  rw [← Ideal.Quotient.eq]
  simp only [map_prod, map_pow, h]

end UntiltChange

theorem moveRespectsSimilarity {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : MoveRespectsSimilarity V nB SB := by
  intro hac CB N l j₁ j₂ jβ₁ jβ₂ τ₁ τ₂ β g₁ g₂ hN hj₁ hj₂ _ hg₁ hg₂ hS hm₁ hm₂ _ hD₂
  obtain ⟨hsc, hd, hgS⟩ := hS
  have hF₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₂ τ₂ hj₂
  have hL₁ := MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift V CB N hN j₁ jβ₁ τ₁ β hj₁ hm₁
  have hL₂ := MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift V CB N hN j₂ jβ₂ τ₂ β hj₂ hm₂
  set r := V.v (∏ i, τ₁ i ^ CB.α i) with hr
  set B : ℝ≥0 := r ^ (N + 1) with hB
  have hrlt : r < 1 := hj₁.2.2
  have hBr : B ≤ r := pow_le_of_le_one zero_le hrlt.le (by omega)
  have hB1 : B ≤ 1 := hBr.trans hrlt.le
  have hτ0 : ∀ i ∈ CB.xs, V.v (τ₁ i) ≠ 0 := by
    intro i hi h0
    apply hj₁.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := CB.α_pos i hi; omega)
  set νn : Fin nB → ℝ≥0 := fun i => if i ∈ CB.xs then V.v (τ₁ i) else 1 with hνn
  have hνpos : ∀ i, 0 < νn i := by
    intro i
    simp only [hνn]
    split_ifs with hi
    · exact pos_iff_ne_zero.2 (hτ0 i hi)
    · exact one_pos
  have hνle : ∀ i, νn i ≤ 1 := by
    intro i
    simp only [hνn]
    split_ifs
    · exact V.le_one _
    · exact le_rfl
  obtain ⟨hTm₂, hmul₂, hadd₂, -, -, -, -, -, -, hunit₂, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hF₂
  obtain ⟨hTm, hmul, hadd, -, hzero, hle1, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD₂
  have hdiff₂ : ∀ i, untiltNorm V (j₂ (CB.definingEquation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have h := (Finset.le_sup (f := fun i => untiltNorm V (j₂ (CB.definingEquation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) /
      untiltNorm V (j₂ (CB.definingEquation p)) (j₁ (CB.logFactor i))) (Finset.mem_univ i)).trans hd
    rw [MoveIndependentOfLiftAndModulus.untiltNorm_logFactor V CB j₁ τ₁ hj₁ _ hF₂ i] at h
    exact (div_le_iff₀ (hνpos i)).1 h
  have hτle : ∀ i ∈ CB.xs, V.v (τ₂ i) ≤ V.v (τ₁ i) := by
    intro i hi
    obtain ⟨w₁, hw₁, e₁⟩ := hj₁.1 i hi
    obtain ⟨w₂, hw₂, e₂⟩ := hj₂.1 i hi
    have e : j₂ (CB.coord i) = j₁ (CB.coord i) + (j₂ (CB.coord i) - j₁ (CB.coord i)) := by ring
    have hl : untiltNorm V (j₂ (CB.definingEquation p)) (j₂ (CB.coord i)) = V.v (τ₂ i) := by
      rw [e₂, hmul₂, hTm₂, hunit₂ _ hw₂, mul_one]
    have hl1 : untiltNorm V (j₂ (CB.definingEquation p)) (j₁ (CB.coord i)) = V.v (τ₁ i) := by
      rw [e₁, hmul₂, hTm₂, hunit₂ _ hw₁, mul_one]
    have h := hadd₂ (j₁ (CB.coord i)) (j₂ (CB.coord i) - j₁ (CB.coord i))
    rw [← e, hl, hl1] at h
    refine h.trans (max_le le_rfl ?_)
    have h2 := hdiff₂ i
    simp only [hνn, if_pos hi] at h2
    exact h2.trans (mul_le_of_le_one_left zero_le hB1)
  have hπ₂ : V.v (∏ i, τ₂ i ^ CB.α i) ≤ r := by
    rw [hr, map_prod, map_prod]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [map_pow, map_pow]
    by_cases hi : i ∈ CB.xs
    · exact pow_le_pow_left₀ zero_le (hτle i hi) _
    · rw [CB.α_zero i hi, pow_zero, pow_zero]
  have hdvm := MoveIndependentOfLiftAndModulus.chartDistance_le_of_isMoveLift V CB N j₂ jβ₂ τ₂ β hj₂ hm₂ hD₂
  have hdvm' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₂ jβ₂ ≤ r ^ N := hdvm.trans (pow_le_pow_left₀ zero_le hπ₂ N)
  have hdvlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j₂ jβ₂ < 1 := lt_of_le_of_lt hdvm' (pow_lt_one₀ zero_le hrlt (by omega))
  have hb1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltNormLeBoundaryValueMulDist V nB SB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap _ _) hac CB j₂ jβ₂ τ₂ τ₂ hj₂ hL₂ hm₂.1 hdvlt
  have hFF : untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.definingEquation p)) ≤ B := by
    refine hb1.trans ?_
    rw [hB, pow_succ']
    exact mul_le_mul' hπ₂ hdvm'
  have hξξ : untiltNorm V (j₂ (CB.definingEquation p)) (jβ₂ (CB.definingEquation p)) ≤ B := by
    rw [← (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hF₂ hD₂).1]; exact hFF
  have hT : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have h2 := hdiff₂ i
    by_cases hi : i ∈ CB.xs
    · simp only [hνn, if_pos hi] at h2 ⊢
      obtain ⟨w₁, hw₁, e₁⟩ := hj₁.1 i hi
      obtain ⟨w₂, hw₂, e₂⟩ := hj₂.1 i hi
      obtain ⟨e, hee⟩ := V.dvd_of_le (τ₂ i) (τ₁ i) (hτle i hi)
      have hdd : j₂ (CB.coord i) - j₁ (CB.coord i) =
          WittVector.teichmuller p (τ₁ i) * (WittVector.teichmuller p e * w₂ - w₁) := by
        rw [e₁, e₂, hee, map_mul]; ring
      rw [hdd] at h2 ⊢
      exact UntiltChange.untiltNorm_teichmuller_mul_le_of_change_untilt V _ _ hF₂ hD₂ B (τ₁ i) _ (hτ0 i hi) h2 hξξ
    · simp only [hνn, if_neg hi] at h2 ⊢
      rw [mul_one] at h2 ⊢
      exact ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hD₂ hF₂).2 _).trans (max_le h2 hξξ)
  have hTle : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B := fun i =>
    (hT i).trans (mul_le_of_le_one_right zero_le (hνle i))
  have hXd : untiltNorm V (jβ₂ (CB.definingEquation p))
      (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) ≤ B :=
    UntiltChange.untiltNorm_le_of_mem_span V _ hD₂ B _ (by rintro _ ⟨l, rfl⟩; exact hTle l) _ (UntiltChange.map_sub_map_prod_pow_mem_span_coord_sub CB j₁ j₂ N)
  have hνd : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₂ (CB.logFactor i) - j₁ (CB.logFactor i)) ≤ B * νn i := by
    intro i
    by_cases hi : i ∈ CB.xs
    · have e : CB.logFactor i = CB.coord i := by unfold StrictLogChart.logFactor; rw [if_pos hi]
      rw [e]; exact hT i
    · have e : CB.logFactor i = 1 := by unfold StrictLogChart.logFactor; rw [if_neg hi]
      rw [e, map_one, map_one, sub_self, (hzero 0).2 (Ideal.zero_mem _)]; exact zero_le
  have hjν : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (j₁ (CB.logFactor i)) = νn i := MoveIndependentOfLiftAndModulus.untiltNorm_logFactor V CB j₁ τ₁ hj₁ _ hD₂
  have hden : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (jβ₁ (CB.logFactor i)) = νn i := MoveIndependentOfLiftAndModulus.untiltNorm_logFactor V CB jβ₁ τ₁ hL₁ _ hD₂
  have hnum : ∀ i, untiltNorm V (jβ₂ (CB.definingEquation p)) (jβ₂ (CB.coord i) - jβ₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have hid : jβ₂ (CB.coord i) - jβ₁ (CB.coord i) =
        (j₂ (CB.coord i) - j₁ (CB.coord i)) +
        (j₂ (CB.logFactor i) - j₁ (CB.logFactor i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) +
        j₁ (CB.logFactor i) * (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) *
          WittVector.teichmuller p (β i) := by
      rw [hm₂.2 i, hm₁.2 i]; ring
    have h2 : untiltNorm V (jβ₂ (CB.definingEquation p)) ((j₂ (CB.logFactor i) - j₁ (CB.logFactor i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) *
        WittVector.teichmuller p (β i)) ≤ B * νn i := by
      rw [hmul, hmul]
      exact (mul_le_of_le_one_right zero_le (hle1 _)).trans
        ((mul_le_of_le_one_right zero_le (hle1 _)).trans (hνd i))
    have h3 : untiltNorm V (jβ₂ (CB.definingEquation p)) (j₁ (CB.logFactor i) *
        (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) *
        WittVector.teichmuller p (β i)) ≤ B * νn i := by
      rw [hmul, hmul, hjν i]
      refine (mul_le_of_le_one_right zero_le (hle1 _)).trans ?_
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hXd zero_le
    rw [hid]
    exact (hadd _ _).trans (max_le ((hadd _ _).trans (max_le (hT i) h2)) h3)
  have hsc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB jβ₁ jβ₂ :=
    MoveLiftAdditive.isNear_trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_symm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j₁ τ₁ hj₁)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB jβ₁ τ₁ hL₁) hm₁.1) (MoveLiftAdditive.isNear_trans hsc hm₂.1)
  refine ⟨hsc', ?_, fun a => ?_⟩
  · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    rw [hden i]
    exact (div_le_iff₀ (hνpos i)).2 (hnum i)
  · obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
    obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
    have h := hgS a
    have hg1n : untiltNorm V (j₂ (CB.definingEquation p)) (g₁ a) = V.v c₁ := by
      rw [e₁, hmul₂, hTm₂, hunit₂ _ hw₁, mul_one]
    have hc : V.v c₂ ≤ V.v c₁ := by
      have e : g₂ a = g₁ a + (g₂ a - g₁ a) := by ring
      have h' := hadd₂ (g₁ a) (g₂ a - g₁ a)
      have hg2n : untiltNorm V (j₂ (CB.definingEquation p)) (g₂ a) = V.v c₂ := by
        rw [e₂, hmul₂, hTm₂, hunit₂ _ hw₂, mul_one]
      rw [← e, hg1n, hg2n] at h'
      rw [hg1n] at h
      exact h'.trans (max_le le_rfl (h.trans (mul_le_of_le_one_left zero_le hrlt.le)))
    obtain ⟨e, hee⟩ := V.dvd_of_le c₂ c₁ hc
    have hdg : g₂ a - g₁ a = WittVector.teichmuller p c₁ * (WittVector.teichmuller p e * w₂ - w₁) := by
      rw [e₁, e₂, hee, map_mul]; ring
    by_cases h0 : V.v c₁ = 0
    · rw [hdg, V.eq_zero _ h0, WittVector.teichmuller_zero, zero_mul, (hzero 0).2 (Ideal.zero_mem _)]
      exact zero_le
    · rw [hdg, e₁, hmul (WittVector.teichmuller p c₁) w₁, hTm, hunit _ hw₁, mul_one]
      refine UntiltChange.untiltNorm_teichmuller_mul_le_of_change_untilt V _ _ hF₂ hD₂ r c₁ _ h0 ?_ (hξξ.trans hBr)
      rw [← hdg, ← hg1n]; exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
