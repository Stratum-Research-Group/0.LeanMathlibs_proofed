import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartCenterSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open NNReal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.maximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.mem_maximalIdeal_iff (V : PerfectCompleteValuation p O) (x : O) : x ∈ maximalIdeal V ↔ V.v x < 1 := Iff.rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.instIsPrimeMaximalIdeal (V : PerfectCompleteValuation p O) : (maximalIdeal V).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : O) ∈ maximalIdeal V := h ▸ Submodule.mem_top
    rw [mem_maximalIdeal_iff, map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' {a b} h := by
    rw [mem_maximalIdeal_iff, map_mul] at h
    by_contra hc
    rw [not_or, mem_maximalIdeal_iff, mem_maximalIdeal_iff, not_lt, not_lt] at hc
    have ha : V.v a = 1 := le_antisymm (V.le_one a) hc.1
    have hb : V.v b = 1 := le_antisymm (V.le_one b) hc.2
    rw [ha, hb, one_mul] at h
    exact lt_irrefl _ h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.residueMap (V : PerfectCompleteValuation p O) : WittVector p O →+* O ⧸ maximalIdeal V :=
  (Ideal.Quotient.mk (maximalIdeal V)).comp WittVector.constantCoeff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.residueMap_eq_zero_iff (V : PerfectCompleteValuation p O) (x : WittVector p O) :
    residueMap V x = 0 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  rw [residueMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_maximalIdeal_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.residueMap_eq_zero_of_mem_span (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {ξ}) :
    residueMap V x = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul]
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  have h0 : residueMap V (WittVector.teichmuller p a + (p : WittVector p O) * w) = 0 := by
    rw [residueMap_eq_zero_iff, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
    exact ha
  rw [h0, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.isUnit_of_residueMap_ne_zero (V : PerfectCompleteValuation p O) {x : WittVector p O} (hx : residueMap V x ≠ 0) : IsUnit x := by
  rw [Ne, residueMap_eq_zero_iff, not_lt] at hx
  have h1 : V.v (WittVector.constantCoeff x) = 1 := le_antisymm (V.le_one _) hx
  rw [UntiltLocalRing.isUnit_iff_isUnit_coeff_zero]
  rw [← UntiltLocalRing.isUnit_iff_v_eq_one V, WittVector.constantCoeff_apply] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap.untiltNorm_map_prod_coord_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n : ℕ} {S : Type*}
    [CommRing S]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) = V.v (∏ i, τ i ^ C.α i) := by
  obtain ⟨htm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  let N : WittVector p O →* ℝ≥0 := ⟨⟨untiltNorm V ξ, hunit 1 isUnit_one⟩, hmul⟩
  have hN : ∀ x, N x = untiltNorm V ξ x := fun _ => rfl
  rw [map_prod, ← hN, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, map_pow, hN]
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, hjt⟩ := hj.1 i hi
    rw [hjt, hmul, htm, hunit _ hw, mul_one]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap
