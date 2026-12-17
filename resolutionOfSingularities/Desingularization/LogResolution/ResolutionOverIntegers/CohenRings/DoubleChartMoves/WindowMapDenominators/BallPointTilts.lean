import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isDistinguished_apply_distinguishedPowerSeries {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {n : ℕ}
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hπ : Vp.v π₀ < 1) :
    IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ h)) := by
  rw [OpenUnitBallEvaluation.map_distinguishedPowerSeries]
  exact isDistinguishedSubTeichmuller Vp _ _ hπ

namespace UntiltPointOfRingHom
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
  simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.constantCoeff_p : WittVector.constantCoeff ((p : WittVector p O)) = 0 := by
  rw [map_natCast]
  exact CharP.cast_eq_zero O p

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.v_constantCoeff_lt_one {Vp : PerfectCompleteValuation p O} {ξ : WittVector p O} (h : IsDistinguished Vp ξ) :
    Vp.v (WittVector.constantCoeff ξ) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  rw [map_add, map_mul, constantCoeff_teichmuller, constantCoeff_p, zero_mul, add_zero]
  exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.v_constantCoeff_lt_one_of_mem_span {Vp : PerfectCompleteValuation p O} {ξ x : WittVector p O} (h : IsDistinguished Vp ξ) (hx : x ∈ Ideal.span {ξ}) :
    Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, Vp.v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) (v_constantCoeff_lt_one h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.v_eq_one_of_isUnit {Vp : PerfectCompleteValuation p O} {u : O} (hu : IsUnit u) : Vp.v u = 1 := by
  obtain ⟨w, rfl⟩ := hu
  have h := Vp.v.map_mul (w : O) (↑w⁻¹ : O)
  rw [Units.mul_inv, Vp.v.map_one] at h
  refine le_antisymm (Vp.le_one _) ?_
  calc (1 : ℝ≥0) = Vp.v (w : O) * Vp.v (↑w⁻¹ : O) := h
    _ ≤ Vp.v (w : O) := mul_le_of_le_one_right zero_le (Vp.le_one _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isUnit_of_v_eq_one {Vp : PerfectCompleteValuation p O} {u : O} (hu : Vp.v u = 1) : IsUnit u :=
  isUnit_of_dvd_one (Vp.dvd_of_le 1 u (by rw [hu, Vp.v.map_one]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.apply_C {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (x : WittVector p O) : ψ (MvPowerSeries.C x) = x := by
  simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.exists_tilt_mul_oneUnit {Vp : PerfectCompleteValuation p O} (hS : SharpSurjective Vp) {ξ₁ ξ₂ : WittVector p O} (h1 : IsDistinguished Vp ξ₁)
    (h2 : IsDistinguished Vp ξ₂) (T : O) (U : WittVector p O) (hU : IsUnit U) (ε : O) (hε : Vp.v ε < 1) :
    ∃ vb c : O, WittVector.teichmuller p T * U - WittVector.teichmuller p vb ∈ Ideal.span {ξ₁} ∧
      WittVector.teichmuller p T * U * (1 + WittVector.teichmuller p ε) - WittVector.teichmuller p (vb * c) ∈
        Ideal.span {ξ₂} ∧ Vp.v (c - 1) < 1 := by
  obtain ⟨w₁, hw₁⟩ := hS ξ₁ h1 U
  obtain ⟨w₂, hw₂⟩ := hS ξ₂ h2 (U * (1 + WittVector.teichmuller p ε))
  have hU0 : Vp.v (WittVector.constantCoeff U) = 1 := v_eq_one_of_isUnit (hU.map _)
  have e1 := v_constantCoeff_lt_one_of_mem_span h1 hw₁
  rw [map_sub, constantCoeff_teichmuller] at e1
  have e2 := v_constantCoeff_lt_one_of_mem_span h2 hw₂
  rw [map_sub, map_mul, map_add, map_one, constantCoeff_teichmuller, constantCoeff_teichmuller] at e2
  have hw1 : Vp.v w₁ = 1 := by
    have hlt : Vp.v (-(WittVector.constantCoeff U - w₁)) < Vp.v (WittVector.constantCoeff U) := by
      rw [Valuation.map_neg, hU0]
      exact e1
    have := Valuation.map_add_eq_of_lt_left Vp.v hlt
    rw [hU0] at this
    rwa [show WittVector.constantCoeff U + -(WittVector.constantCoeff U - w₁) = w₁ by ring] at this
  have hu := isUnit_of_v_eq_one (Vp := Vp) hw1
  have hd : Vp.v (w₂ - w₁) < 1 := by
    have e3 : Vp.v (WittVector.constantCoeff U * ε) < 1 := by
      rw [Vp.v.map_mul, hU0, one_mul]
      exact hε
    have hsum : w₂ - w₁ = (WittVector.constantCoeff U - w₁) + (-(WittVector.constantCoeff U * (1 + ε) - w₂)
        + WittVector.constantCoeff U * ε) := by ring
    rw [hsum]
    refine Valuation.map_add_lt _ e1 (Valuation.map_add_lt _ ?_ e3)
    rw [Valuation.map_neg]
    exact e2
  refine ⟨T * w₁, w₂ * ↑hu.unit⁻¹, ?_, ?_, ?_⟩
  · rw [map_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hw₁
  · have : T * w₁ * (w₂ * ↑hu.unit⁻¹) = T * w₂ := by
      rw [show T * w₁ * (w₂ * ↑hu.unit⁻¹) = T * w₂ * (w₁ * ↑hu.unit⁻¹) by ring, IsUnit.mul_val_inv, mul_one]
    rw [this, map_mul, mul_assoc, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hw₂
  · have : w₂ * ↑hu.unit⁻¹ - 1 = (w₂ - w₁) * ↑hu.unit⁻¹ := by
      rw [sub_mul, IsUnit.mul_val_inv]
    rw [this, Vp.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (Vp.le_one _)) hd

end UntiltPointOfRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ballPointTiltsEqOneUnitMul (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : BallPointTiltsEqOneUnitMul Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D hM P₁ j₁ τ₁ hL ε ψ hψ Q hQv a
  have hS : SharpSurjective Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hStd.2.1
  obtain ⟨-, hlift, hval⟩ := hL
  have hfac : ∀ i, ∃ (T : O) (U : WittVector p O), IsUnit U ∧
      j₁ (D.c.C.coord i) ^ D.B.av a i = WittVector.teichmuller p T * U := by
    intro i
    by_cases hi : i ∈ D.c.C.xs
    · obtain ⟨w, hw, e⟩ := hlift.1 i hi
      exact ⟨τ₁ i ^ D.B.av a i, w ^ D.B.av a i, hw.pow _, by rw [e, mul_pow, map_pow]⟩
    · exact ⟨1, 1, isUnit_one, by rw [hM a i hi, pow_zero, map_one, one_mul]⟩
  choose T U hU hFactorEq using hfac
  have hBv : j₁ (D.B.v a) = WittVector.teichmuller p (∏ i, T i) * ((∏ i, U i) * j₁ (D.B.uv a)) := by
    rw [D.B.hv a, map_mul, map_prod]
    simp only [map_pow, hFactorEq]
    rw [Finset.prod_mul_distrib, map_prod]
    ring
  have hUU : IsUnit ((∏ i, U i) * j₁ (D.B.uv a)) :=
    (Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => hU i)).mul
      ((D.B.uv_unit a).map j₁)
  obtain ⟨vb, c, m1, m2, hc⟩ := UntiltPointOfRingHom.exists_tilt_mul_oneUnit hS P₁.dist Q.dist (∏ i, T i) _ hUU
    (ε (Fin.natAdd D.cB.n a)) (hψ.1 _)
  refine ⟨vb, c, ?_, ?_, hc⟩
  · obtain ⟨a', ha', hι⟩ := D.hv a
    obtain ⟨hm, hη⟩ := hval a' (D.B.v a) hι.symm
    have hmv : X'.v a ∈ P₁.R := by
      rw [← ha']
      exact hm
    refine ⟨hmv, ?_⟩
    have e : P₁.η ⟨X'.v a, hmv⟩ = P₁.η ⟨_, hm⟩ := by
      congr 1
      exact Subtype.ext ha'.symm
    rw [e, ← hη, hBv]
    congr 1
    exact Ideal.Quotient.eq.2 m1
  · obtain ⟨ha, hQ⟩ := hQv a
    refine ⟨ha, ?_⟩
    rw [hQ]
    congr 1
    rw [map_mul, map_add, map_one, UntiltPointOfRingHom.apply_C, hψ.2, hBv]
    exact Ideal.Quotient.eq.2 m2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
