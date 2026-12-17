import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (hN : 1 ≤ N)
    (j j' : SB →+* WittVector p O)
    (τ β : Fin nB → O) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hm : IsMoveLift V CB N j β j') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j' τ := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
    hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
  rw [hm.2 i, hW]
  unfold StrictLogChart.logFactor
  rw [if_pos hi, he]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.untiltNorm_logFactor (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j : SB →+* WittVector p O)
    (τ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (i : Fin nB) :
    untiltNorm V ξ (j (CB.logFactor i)) = if i ∈ CB.xs then V.v (τ i) else 1 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  unfold StrictLogChart.logFactor
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, hmul, hTm, hunit w hw, mul_one]
  · rw [map_one, hunit 1 isUnit_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.chartDistance_le_of_isMoveLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ)
    (j j' : SB →+* WittVector p O) (τ β : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hm : IsMoveLift V CB N j β j') (hD : IsDistinguished V (j' (CB.definingEquation p))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V CB j j' ≤ V.v (∏ i, τ i ^ CB.α i) ^ N := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  obtain ⟨hTm, hmul, -, -, -, hle1, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine Finset.sup_le fun i _ => ?_
  rw [hm.2 i, add_sub_cancel_left, hW, hmul, hmul, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow]
  set a := untiltNorm V (j' (CB.definingEquation p)) (j (CB.logFactor i))
  by_cases ha : a = 0
  · rw [ha, div_zero]; exact zero_le
  · rw [mul_assoc, mul_div_cancel_left₀ _ ha]
    exact mul_le_of_le_one_right zero_le (hle1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.v_eq_of_isLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j j₂ : SB →+* WittVector p O)
    (τ τ₂ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hj₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂)
    (hjj : ∀ s, j₂ s - j s ∈ Ideal.span {j (CB.definingEquation p)})
    (i : Fin nB) (hi : i ∈ CB.xs) : V.v (τ₂ i) = V.v (τ i) := by
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j τ hj
  have h1 := untiltNorm_logFactor V CB j τ hj _ hF i
  have h2 := untiltNorm_logFactor V CB j₂ τ₂ hj₂ _ hF i
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hF
  rw [if_pos hi] at h1 h2
  rw [← h1, ← h2]
  exact hcong _ _ (hjj _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.v_prod_pow_eq_of_isLift (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j j₂ : SB →+* WittVector p O)
    (τ τ₂ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hj₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂)
    (hjj : ∀ s, j₂ s - j s ∈ Ideal.span {j (CB.definingEquation p)}) :
    V.v (∏ i, τ₂ i ^ CB.α i) = V.v (∏ i, τ i ^ CB.α i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow]
  by_cases hi : i ∈ CB.xs
  · rw [v_eq_of_isLift V CB j j₂ τ τ₂ hj hj₂ hjj i hi]
  · rw [CB.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.exists_sub_coord_eq_teichmuller_mul (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j j₂ : SB →+* WittVector p O)
    (τ τ₂ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (hj₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j₂ τ₂)
    (hjj : ∀ s, j₂ s - j s ∈ Ideal.span {j (CB.definingEquation p)})
    (i : Fin nB) (hi : i ∈ CB.xs) :
    ∃ d ∈ Ideal.span {j (CB.definingEquation p)}, j₂ (CB.coord i) - j (CB.coord i) = WittVector.teichmuller p (τ i) * d := by
  have hF := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB j τ hj
  obtain ⟨hTm, hmul, -, -, hzero, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hF
  obtain ⟨w, -, he⟩ := hj.1 i hi
  obtain ⟨w₂, -, he₂⟩ := hj₂.1 i hi
  obtain ⟨e, hee⟩ := V.dvd_of_le (τ₂ i) (τ i) (le_of_eq (v_eq_of_isLift V CB j j₂ τ τ₂ hj hj₂ hjj i hi))
  have hτ0 : V.v (τ i) ≠ 0 := by
    intro h0
    apply hj.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := CB.α_pos i hi; omega)
  have hd : j₂ (CB.coord i) - j (CB.coord i) =
      WittVector.teichmuller p (τ i) * (WittVector.teichmuller p e * w₂ - w) := by
    rw [he, he₂, hee, map_mul]; ring
  refine ⟨WittVector.teichmuller p e * w₂ - w, ?_, hd⟩
  rw [← hzero]
  have h0 := (hzero _).2 (hjj (CB.coord i))
  rw [hd, hmul, hTm] at h0
  exact (mul_eq_zero.1 h0).resolve_left hτ0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.teichmuller_sub_sub_mem_span_p (b a : O) :
    WittVector.teichmuller p b - WittVector.teichmuller p a - WittVector.teichmuller p (b - a) ∈
      Ideal.span {(p : WittVector p O)} := by
  rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero]
  change WittVector.constantCoeff (WittVector.teichmuller p b - WittVector.teichmuller p a -
    WittVector.teichmuller p (b - a)) = 0
  rw [map_sub, map_sub]
  change (WittVector.teichmuller p b).coeff 0 - (WittVector.teichmuller p a).coeff 0 -
    (WittVector.teichmuller p (b - a)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero,
    WittVector.teichmuller_coeff_zero]
  ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus
