import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.UntiltPointOfChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPointsOfMonomialBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerSpanTransition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltPointOfRingHom
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isUnit_one_add_teichmuller_of_lt_one {Vp : PerfectCompleteValuation p O} (x : O) (hx : Vp.v x < 1) :
    IsUnit (1 + WittVector.teichmuller p x) := by
  rw [OpenUnitBallEvaluation.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply, map_add, map_one, constantCoeff_teichmuller]
  apply isUnit_of_v_eq_one (Vp := Vp)
  have := Valuation.map_add_eq_of_lt_left Vp.v (x := 1) (y := x) (by rw [Vp.v.map_one]; exact hx)
  rwa [Vp.v.map_one] at this

variable {n l : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.map_coord_eq_add_logFactor_mul_teichmuller (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (ρ : O)
    (J : S →+* MvPowerSeries (Fin (n + l)) (WittVector p O))
    (hJ : ∀ i, J (C.coord i) = MvPowerSeries.C (j (C.coord i)) +
      MvPowerSeries.C (j (C.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i))
    (ε : Fin (n + l) → O)
    (ψ : MvPowerSeries (Fin (n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : ∀ i, ψ (MvPowerSeries.X i) = WittVector.teichmuller p (ε i)) (i : Fin n) :
    ψ (J (C.coord i)) = j (C.coord i) + j (C.logFactor i) * WittVector.teichmuller p (ρ * ε (Fin.castAdd l i)) := by
  rw [hJ, map_add, map_mul, apply_C, apply_C, hψ, map_mul, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isLift_comp_of_isOpenUnitBallPoint {Vp : PerfectCompleteValuation p O} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (τ : Fin n → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ) (ρ : O) (J : S →+* MvPowerSeries (Fin (n + l)) (WittVector p O))
    (hJ : ∀ i, J (C.coord i) = MvPowerSeries.C (j (C.coord i)) +
      MvPowerSeries.C (j (C.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i))
    (ε : Fin (n + l) → O)
    (ψ : MvPowerSeries (Fin (n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint Vp ε ψ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C (ψ.toRingHom.comp J) τ := by
  refine ⟨fun i hi => ?_, hj.2⟩
  obtain ⟨w, hw, e⟩ := hj.1 i hi
  have hν : C.logFactor i = C.coord i := if_pos hi
  have hlt : Vp.v (ρ * ε (Fin.castAdd l i)) < 1 := by
    rw [Vp.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) (hψ.1 _)
  refine ⟨w * (1 + WittVector.teichmuller p (ρ * ε (Fin.castAdd l i))),
    hw.mul (isUnit_one_add_teichmuller_of_lt_one (Vp := Vp) _ hlt), ?_⟩
  show ψ (J (C.coord i)) = _
  rw [map_coord_eq_add_logFactor_mul_teichmuller C j ρ J hJ ε ψ hψ.2 i, hν, e]; ring

end
end UntiltPointOfRingHom

namespace UntiltPointOfRingHom
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n l : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.isNear_comp_of_isOpenUnitBallPoint {Vp : PerfectCompleteValuation p O} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin (n + l)) (WittVector p O))
    (hcc : ∀ s, MvPowerSeries.constantCoeff (J s) = j s) (ε : Fin (n + l) → O)
    (ψ : MvPowerSeries (Fin (n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint Vp ε ψ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp C j (ψ.toRingHom.comp J) := by
  obtain ⟨c, hc, hci⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.exists_valuation_eq_ballRadius Vp ε
  have hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hψ.1 i
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span c (hc ▸ hrad) fun s => ?_
  have hm := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltNormSpanBounds.apply_mem_span_teichmuller_of_constantCoeff_eq_zero Vp (J s - MvPowerSeries.C (j s)) (by simp [hcc]) ε ψ hψ c hci
  rw [map_sub, apply_C] at hm
  exact Ideal.span_mono (by simp) hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.chartDistance_lt_v {Vp : PerfectCompleteValuation p O} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O) (ρ : O) (hρ : 0 < Vp.v ρ)
    (J : S →+* MvPowerSeries (Fin (n + l)) (WittVector p O))
    (hJ : ∀ i, J (C.coord i) = MvPowerSeries.C (j (C.coord i)) +
      MvPowerSeries.C (j (C.logFactor i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i))
    (ε : Fin (n + l) → O)
    (ψ : MvPowerSeries (Fin (n + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint Vp ε ψ) (hD : IsDistinguished Vp (ψ (J (C.definingEquation p)))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp C j (ψ.toRingHom.comp J) < Vp.v ρ := by
  obtain ⟨hTm, hmul, -⟩ := ChartDistanceProperties.untiltNormIsValuation Vp _ hD
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine (Finset.sup_lt_iff hρ).2 fun i _ => ?_
  show untiltNorm Vp (ψ (J (C.definingEquation p))) (ψ (J (C.coord i)) - j (C.coord i)) / untiltNorm Vp (ψ (J (C.definingEquation p))) (j (C.logFactor i)) < _
  rw [map_coord_eq_add_logFactor_mul_teichmuller C j ρ J hJ ε ψ hψ.2 i, add_sub_cancel_left, hmul, hTm]
  have hlt : Vp.v (ρ * ε (Fin.castAdd l i)) < Vp.v ρ := by
    rw [Vp.v.map_mul]; exact mul_lt_of_lt_one_right hρ (hψ.1 _)
  by_cases ha : untiltNorm Vp (ψ (J (C.definingEquation p))) (j (C.logFactor i)) = 0
  · rw [ha, zero_mul, zero_div]; exact hρ
  · rw [mul_div_cancel_left₀ _ ha]; exact hlt

end
end UntiltPointOfRingHom

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ballPointIsOpenMove_of_existsChartReadingBallPointOfMonomialBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hC : ExistsChartReadingBallPointOfMonomialBase Λ p κ red s t φ) : BallPointIsOpenMoveOfMonomialBase Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D hM P₁ j₁ τ₁ τB ρ ιB h hP hL hBaseLift hπB hρ
    hFF hcc ht ε ψ hψ
  have hCy : UntiltFieldIsValued Vp := hStd.2.2.2.2.2
  have hπ₀1 : Vp.v (∏ i, τB i ^ D.cB.C.α i) < 1 := hBaseLift.2.2
  have hDQ : IsDistinguished Vp (ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h)) := isDistinguished_apply_distinguishedPowerSeries Vp _ h ψ hπ₀1
  obtain ⟨A, θ, hAc, hAX, hvB, hvv⟩ := hC hB K K' F₀ N X' V O Vp hStd R D hM P₁ j₁ τ₁ τB ρ ιB h hP hL hBaseLift hπB
    hρ hFF hcc ht ε ψ hψ
  obtain ⟨hN1Q, -, -, -, hN0Q, hN6Q, -⟩ := hCy _ hDQ
  have hLQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp D.cB.C (ψ.toRingHom.comp ιB) τB :=
    UntiltPointOfRingHom.isLift_comp_of_isOpenUnitBallPoint D.cB.C (j₁.comp D.B.L.Φ) τB hBaseLift ρ ιB ht ε ψ hψ
  have hjQFF : ψ (ιB (D.cB.C.definingEquation p)) = ψ (distinguishedPowerSeries (∏ i, τB i ^ D.cB.C.α i) h) := by rw [hFF]
  obtain ⟨hgA, hθg⟩ := hvB _ _ (UntiltChartLift.toQuotient_prod_coordinate_pow_exponent D.cB).symm
  have hnorm : untiltRingNorm Vp _ (θ ⟨_, hgA⟩) = Vp.v (∏ i, τB i ^ D.cB.C.α i) := by
    rw [hθg, hN1Q]
    exact UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp D.cB.C hDQ (ψ.toRingHom.comp ιB) τB
      (fun i hi => UntiltChartLift.untiltNorm_lift_coord Vp hLQ hDQ i hi)
  have hθ1 : untiltRingNorm Vp _ (θ ⟨_, hgA⟩) < 1 := by rw [hnorm]; exact hπ₀1
  have hθ0 : θ ⟨_, hgA⟩ ≠ 0 := by
    intro h0
    have h2 := hnorm
    rw [h0, ← hN6Q, map_zero, (hN0Q 0).2 rfl] at h2
    exact hBaseLift.2.1 (Vp.eq_zero _ h2.symm)
  have hBA : ∀ a : D.cB.A, algebraMap K K' (a : K) ∈ A := by
    intro a
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι a)
    exact (hvB a y hy).1
  obtain ⟨Q, hQξ, hQTilt, hQval⟩ :=
    existsUntiltPointOfChartMap Λ p κ red s t φ hB K K' F₀ N X' V O Vp hStd D.cB A _ θ hDQ hAc hAX hBA ⟨hgA, hθ0, hθ1⟩
  have hQB : ∀ (a : D.cB.A) (sB : D.cB.S), Ideal.Quotient.mk _ sB = D.cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ Q.R,
      Q.η ⟨_, hs⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ (ιB sB))) := by
    intro a y hy; obtain ⟨hs, hθs⟩ := hvB a y hy; exact hQval ⟨_, hs⟩ _ hθs
  have hQv : ∀ a, ∃ ha : X'.v a ∈ Q.R, Q.η ⟨_, ha⟩ = algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _
      (ψ (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))) := by
    intro a; obtain ⟨ha, hθa⟩ := hvv a; exact hQval ⟨_, ha⟩ _ hθa
  obtain ⟨hP₁X, hui⟩ := memTubeOfChartLift Λ p κ red s t φ hB K K' F₀ N X' V O Vp hStd R D P₁ j₁ τ₁ hP hL
  have hT := ballPointTiltsEqOneUnitMul Λ p κ red s t φ hB K K' F₀ N X' V O Vp hStd R D hM P₁ j₁ τ₁ hL ε ψ hψ Q hQv
  have hLOP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') P₁ (j₁.comp D.B.L.Φ) τB := by
    refine ⟨fun a ha => ?_, hBaseLift, fun a y hy => ?_⟩
    · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
      obtain ⟨a', e, -⟩ := D.hΦ ⟨a, ha⟩ y hy
      have e' : IsScalarTower.toAlgHom Λ K K' a = (a' : K') := e.symm
      rw [e']; exact hL.1 _ a'.2
    · obtain ⟨a', e, hι⟩ := D.hΦ a y hy
      obtain ⟨h', hη⟩ := hL.2.2 a' _ hι.symm
      have e' : IsScalarTower.toAlgHom Λ K K' (a : K) = (a' : K') := e.symm
      have hm : IsScalarTower.toAlgHom Λ K K' (a : K) ∈ P₁.R := by rw [e']; exact h'
      refine ⟨hm, ?_⟩
      calc _ = P₁.η ⟨_, h'⟩ := hη
        _ = _ := by congr 1; exact Subtype.ext e'.symm
  have hnO : ∀ (ξ : WittVector p O) (x : UntiltRing Vp ξ), untiltRingNorm Vp ξ x ≤ 1 :=
    fun ξ x => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltNorm_le_one Vp _ _
  have hLOQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') Q (ψ.toRingHom.comp ιB) τB := by
    refine ⟨fun a ha => ?_, hLQ, fun a y hy => ?_⟩
    · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (D.cB.fch.ι ⟨a, ha⟩)
      obtain ⟨hs, hη⟩ := hQB ⟨a, ha⟩ y hy
      refine ⟨hs, ?_⟩
      show Q.seminorm (algebraMap K K' a) ≤ 1
      obtain ⟨-, -, -, -, -, h6, -⟩ := hCy Q.ξ Q.dist
      unfold UntiltPoint.seminorm; rw [dif_pos hs, hη, h6]
      exact_mod_cast hnO _ _
    · obtain ⟨hs, hη⟩ := hQB a y hy
      exact ⟨hs, hη.symm⟩
  have hSame := UntiltPointOfRingHom.isNear_comp_of_isOpenUnitBallPoint D.cB.C (j₁.comp D.B.L.Φ) ιB hcc ε ψ hψ
  have hρpos : 0 < Vp.v ρ := by
    rw [hρ]; refine pow_pos (pos_iff_ne_zero.2 fun h0 => hL.2.1.2.1 (Vp.eq_zero _ h0)) _
  have hdV := UntiltPointOfRingHom.chartDistance_lt_v D.cB.C (j₁.comp D.B.L.Φ) ρ hρpos ιB ht ε ψ hψ (by rw [hjQFF]; exact hDQ)
  have hr : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P₁ ^ N) = Vp.v ρ := by
    rw [hui, hρ, ← NNReal.coe_pow, Real.toNNReal_coe]
  have hIn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (IsScalarTower.toAlgHom Λ K K') P₁ Q
      (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P₁ ^ N)) true := by
    refine ⟨D.cB, j₁.comp D.B.L.Φ, ψ.toRingHom.comp ιB, τB, τB, hLOP, hLOQ, hSame, ?_⟩
    rw [if_pos rfl, hr]; exact hdV
  refine ⟨Q, hQξ, ⟨hP₁X, hQTilt, hIn, fun i => ?_⟩, hQB, hQv⟩
  obtain ⟨vb, c, h1, h2, h3⟩ := hT i
  exact ⟨vb, c, h1, h2, by rw [if_pos rfl]; exact h3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
