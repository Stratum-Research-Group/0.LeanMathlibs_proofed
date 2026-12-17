import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ConstantCoeffToUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltNorm
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_one_add_teichmuller {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {c : O} (hc : Vp.v c < 1) :
    untiltNorm Vp ξ (1 + WittVector.teichmuller p c) = 1 := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff Vp hξ, map_add, map_one, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_teichmuller,
    Ideal.Quotient.eq_zero_iff_mem.mpr (show c ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.maximalIdeal Vp from hc), add_zero]
  exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.v_mul_lt_one {a c : O} (hc : Vp.v c < 1) : Vp.v (a * c) < 1 := by
  rw [Vp.v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (Vp.le_one a)) hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eq_of_sub_mem_span {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) {x y : WittVector p O}
    (h : x - y ∈ Ideal.span {ξ}) : untiltNorm Vp ξ x = untiltNorm Vp ξ y :=
  (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.1 x y h

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {m : ℕ} (ev : MvPowerSeries (Fin m) (WittVector p O) →+* WittVector p O)
  (hevC : ∀ a, ev (MvPowerSeries.C a) = a) {ε : Fin m → O}
  (hevX : ∀ i, ev (MvPowerSeries.X i) = WittVector.teichmuller p (ε i)) (hε : ∀ i, Vp.v (ε i) < 1)
  {ξ' : WittVector p O} (hξ' : IsDistinguished Vp ξ')
include hevC hevX hε hξ'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_coord {nB : ℕ} {SB : Type u} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (jB : SB →+* WittVector p O)
    (τB : Fin nB → O) (hjB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp CB jB τB) (ρ : O) (ιB : SB →+* MvPowerSeries (Fin m) (WittVector p O))
    (ι : Fin nB → Fin m)
    (ht : ∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB (CB.coord i)) +
      MvPowerSeries.C (jB (CB.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (ι i))
    (i : Fin nB) (hi : i ∈ CB.xs) : untiltNorm Vp ξ' (ev (ιB (CB.coord i))) = Vp.v (τB i) := by
  have hν : CB.logFactor i = CB.coord i := if_pos hi
  have e : ev (ιB (CB.coord i)) = jB (CB.coord i) * (1 + WittVector.teichmuller p (ρ * ε (ι i))) := by
    rw [ht i, map_add, map_mul, hevC, hevC, hevX, hν, map_mul (WittVector.teichmuller p)]
    ring
  rw [e, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ' hξ').2.1, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hjB hξ' i hi,
    untiltNorm_one_add_teichmuller Vp hξ' (v_mul_lt_one Vp (hε _)), mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_baseMonomial {nB : ℕ} {SB : Type u} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (jB : SB →+* WittVector p O)
    (τB : Fin nB → O) (hjB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp CB jB τB) (ρ : O) (ιB : SB →+* MvPowerSeries (Fin m) (WittVector p O))
    (ι : Fin nB → Fin m)
    (ht : ∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB (CB.coord i)) +
      MvPowerSeries.C (jB (CB.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (ι i))
    (e : Fin nB → ℕ) (he : ∀ j ∉ CB.xs, e j = 0) :
    untiltNorm Vp ξ' (ev (ιB (∏ j, CB.coord j ^ e j))) = Vp.v (∏ j, τB j ^ e j) := by
  have h1 : untiltNorm Vp ξ' (ev (ιB (∏ j, CB.coord j ^ e j))) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ' (ev (ιB (∏ j, CB.coord j ^ e j))) := rfl
  rw [h1, map_prod, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_pow, map_pow, map_pow]
  by_cases hj : j ∈ CB.xs
  · exact congrArg (· ^ e j) (untiltNorm_eval_coord Vp ev hevC hevX hε hξ' CB jB τB hjB ρ ιB ι ht j hj)
  · rw [he j hj, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_eval_C_mul_one_add_X (g : WittVector p O) (i : Fin m) :
    untiltNorm Vp ξ' (ev (MvPowerSeries.C g * (1 + MvPowerSeries.X i))) = untiltNorm Vp ξ' g := by
  rw [map_mul, map_add, map_one, hevC, hevX, (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ' hξ').2.1,
    untiltNorm_one_add_teichmuller Vp hξ' (hε i), mul_one]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.untiltNorm_baseLogLift_var {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB}
    (B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l C) (hIsMonomialBaseLift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsMonomialBaseLift B) {j₁ : S →+* WittVector p O} {τ₁ : Fin n → O}
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j₁ τ₁) {ξ' : WittVector p O} (hξ' : IsDistinguished Vp ξ') (a : Fin l) :
    untiltNorm Vp ξ' (j₁ (B.v a)) = Vp.v (∏ i, τ₁ i ^ B.av a i) := by
  have hu : untiltNorm Vp ξ' (j₁ (B.uv a)) = 1 :=
    (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ' hξ').2.2.2.2.2.2.2.2.2.1 _ ((B.uv_unit a).map j₁)
  have h1 : untiltNorm Vp ξ' (j₁ (B.v a)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ' (j₁ (B.v a)) := rfl
  rw [h1, B.hv a, map_mul, map_mul, map_prod, map_prod, map_prod]
  have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNormMonoidHom Vp ξ' hξ' (j₁ (B.uv a)) = 1 := hu
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · exact congrArg (· ^ B.av a i) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hj hξ' i hi)
  · rw [hIsMonomialBaseLift a i hi, pow_zero, pow_zero]

end

end UntiltNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
