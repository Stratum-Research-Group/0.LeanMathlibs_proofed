import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.BaseMovesCloseSymmTransCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsOfSamePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftValuation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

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
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry

universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.nearBaseOfMovedLift_of_baseLiftOfChartLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseLiftOfChartLift Vp F₀ X' V) (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.ExistsRestrictionLiftIff Vp t K K')
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.BaseChartBallLiftNear Vp F₀) (hPi : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqOfSimilarToMove Vp) (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.NearBaseOfMovedLift Vp F₀ N X' V := by
  intro hPr q j' τ' hj'
  obtain ⟨hN, -, -, -, hAC, hStd⟩ := hPr
  have hDQ₁ : IsDistinguished Vp (q.jQ₁ (q.D₁.c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp _ _ _ _ _ q.hjQ₁.2.1
  have hpi : Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) :=
    hPi hAC q.D₁.c.C q.D₁.cB.C q.D₁.B.L N q.j₁ q.jQ₁ q.τ₁ q.τQ₁ q.β₁ q.jb₁ _ _ hN q.hj₁.2.1 q.hjQ₁.2.1 q.hm₁ q.hd₁
      hDQ₁ q.hs₁
  rw [hpi]
  have hr₂ : Vp.v (∏ i, q.τ₂ i ^ q.D₂.c.C.α i) = Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) :=
    NNReal.coe_injective ((hU hStd q.D₂.c q.P q.j₂ q.τ₂ q.hP q.hj₂).symm.trans
      (hU hStd q.D₁.c q.P q.j₁ q.τ₁ q.hP q.hj₁))
  have hR1 : Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) ^ (N + 1) < 1 :=
    pow_lt_one₀ zero_le q.hj₁.2.1.2.2 (Nat.succ_ne_zero N)
  obtain ⟨τP₂, hP₂, -⟩ := hA q.D₂.c q.D₂.cB q.D₂.B q.D₂.hΦ q.P q.j₂ q.τ₂ q.hj₂
  have hLb₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp q.D₂.cB.C q.jb₂ τP₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveIndependentOfLiftAndModulus.isLift_of_isMoveLift Vp _ N hN _ _ τP₂ q.β₂ hP₂.2.1 q.hm₂
  obtain ⟨τQ₂B, hQ₂B, -⟩ := hA q.D₂.c q.D₂.cB q.D₂.B q.D₂.hΦ q.Q₂ q.jQ₂ q.τQ₂ q.hjQ₂
  obtain ⟨Qr, hQr⟩ := hR q.Q₂
  have hs'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.chartDistance_comm_of_lt_one Vp hAC q.D₂.cB.C hLb₂ q.hb₂.2.1 q.hsc (lt_of_le_of_lt q.hdv hR1)
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC q.D₂.cB.C q.hb₂.2.1 hLb₂ hQ₂B.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift hLb₂ q.hb₂.2.1 q.hsc) q.hs₂.1 hR1
    (by rw [hs'']; exact q.hdv) (by rw [← hr₂]; exact q.hs₂.2.1)
  have hIn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := F₀.π) (U := F₀.X) (AlgHom.id k K) q.Qb Qr
      (Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) ^ (N + 1)) false :=
    ⟨q.D₂.cB, q.j'', q.jQ₂.comp q.D₂.B.L.Φ, q.τ'', τQ₂B, q.hb₂, (hQr _ _ _ _ _).mp hQ₂B, h2.1, by
      simpa using h2.2⟩
  obtain ⟨jX, τX, hX, hscX, hdX⟩ := hBR hAC q.D₁.cB q.Qb Qr q.jb₁ q.τb _ false q.hb₁ hR1.le (fun _ => hR1) hIn
  simp only [Bool.false_eq_true, if_false] at hdX
  obtain ⟨τA, hA1, -⟩ := hA q.D₁.c q.D₁.cB q.D₁.B q.D₁.hΦ q.Q₁ q.jQ₁ q.τQ₁ q.hjQ₁
  obtain ⟨τD, hD1, -⟩ := hA q.D₁.c q.D₁.cB q.D₁.B q.D₁.hΦ q.Q₂ j' τ' hj'
  have hD1' := (hQr _ _ _ _ _).mp hD1
  obtain ⟨hscS, hd0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.liftsOfSamePointNear k K K p O Vp t hAC F₀.π F₀.X q.D₁.cB (AlgHom.id k K) Qr jX
    (j'.comp q.D₁.B.L.Φ) τX τD hX hD1'
  have hs1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.chartDistance_comm_of_lt_one Vp hAC q.D₁.cB.C q.hb₁.2.1 hA1.2.1 q.hs₁.1 (lt_of_le_of_lt q.hs₁.2.1 hR1)
  have h3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC q.D₁.cB.C hA1.2.1 q.hb₁.2.1 hX.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.isNear_symm_of_isLift q.hb₁.2.1 hA1.2.1 q.hs₁.1) hscX hR1
    (by rw [hs1]; exact q.hs₁.2.1) hdX
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ChartDistanceSymmetry.isNear_trans_and_chartDistance_le Vp hAC q.D₁.cB.C hA1.2.1 hX.2.1 hD1'.2.1 h3.1 hscS hR1 h3.2 (by rw [hd0]; exact zero_le)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts
