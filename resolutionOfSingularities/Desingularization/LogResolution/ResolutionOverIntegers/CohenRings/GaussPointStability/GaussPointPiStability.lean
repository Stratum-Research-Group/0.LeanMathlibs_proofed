import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableBumpConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallOfOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart
universe u
variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt.closedMovesOfClosedMoveEq_of_existsLiftNear [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hIP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealNormPullToExtension k) (hOL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FramePointsLieOverBase k)
    (hMonomialNormConstOnOpenBall : OpenMoveReflexivity.MonomialNormConstOnOpenBall k)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) : GaussPointExistence.ClosedMovesOfClosedMoveEq k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hBaseWellBehaved hac hCy F₀ N l X' hb hbig P hP Q hQ Q'
  have hN : 1 ≤ N := hb.1
  have hr : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P := untiltIdealNorm_boundaryIdeal_eq_of_isMove hB hPt hT hIP hOL hMonomialNormConstOnOpenBall hCy hN hQ
  have hr1 := untiltIdealNorm_boundaryIdeal_pow_lt_one (N := N) (X' := X') hN hP
  have hU := fun (n : ℕ) (S : Type u) [CommRing S] => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V n S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap n S)
  have hValuationEqOfIsTilt := ClosedOpenMoves.valuationEqOfIsTiltAt k
  obtain ⟨-, hQt, hball, htilt⟩ := hQ
  obtain ⟨c, j, j', τ, τ', hj, hj', hc, hd⟩ := hball
  rw [if_neg Bool.false_ne_true] at hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := hd.trans_lt hr1
  have hsym := (hU c.n c.S hac c.C j j' j' τ τ' τ' hj.2.1 hj'.2.1 hj'.2.1 hc hc hd1 hd1).1
  constructor
  · rintro ⟨-, hQ't, hballQ, htQ⟩
    rw [hr] at hballQ
    obtain ⟨j'', τ'', hj'', hc', hd2⟩ :=
      hBR K K' p O V hac hCy F₀.π F₀.X (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var) _ c Q Q' j' τ' _ false hj' hr1.le (fun _ => hr1) hballQ
    rw [if_neg Bool.false_ne_true] at hd2
    have hult := (hU c.n c.S hac c.C j' j j'' τ' τ τ'' hj'.2.1 hj.2.1 hj''.2.1 (ClosedMoveSupremum.isNear_symm_of_isLift hj.2.1 hj'.2.1 hc) hc'
      (hsym ▸ hd1) (hd2.trans_lt hr1)).2
    refine ⟨hP, hQ't, ⟨c, j, j'', τ, τ'', hj, hj'', ClosedMoveSupremum.isNear_trans hc hc', ?_⟩, fun i => ?_⟩
    · rw [if_neg Bool.false_ne_true]
      exact hult.trans (max_le (hsym ▸ hd) hd2)
    · obtain ⟨vb1, c1, h1P, h1Q, hc1⟩ := htilt i
      obtain ⟨vb2, c2, h2Q, h2R, hc2⟩ := htQ i
      rw [if_neg Bool.false_ne_true] at hc1 hc2
      obtain ⟨u, hu, hu1⟩ := ClosedOpenMoves.exists_eq_mul_valuation_eq_one_of_valuation_eq V (hValuationEqOfIsTilt K' p O V hCy Q _ _ _ h1Q h2Q)
      refine ⟨vb1, c1 * u * c2, h1P, ?_, ?_⟩
      · have e : vb1 * (c1 * u * c2) = vb2 * c2 := by rw [hu]; ring
        rw [e]; exact h2R
      · rw [if_neg Bool.false_ne_true, map_mul, map_mul, hc1, hu1, hc2, one_mul, one_mul]
  · rintro ⟨-, hQ't, hballP, htP⟩
    obtain ⟨j'', τ'', hj'', hc', hd2⟩ :=
      hBR K K' p O V hac hCy F₀.π F₀.X (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var) _ c P Q' j τ _ false hj hr1.le (fun _ => hr1) hballP
    rw [if_neg Bool.false_ne_true] at hd2
    have hult := (hU c.n c.S hac c.C j j' j'' τ τ' τ'' hj.2.1 hj'.2.1 hj''.2.1 hc hc' hd1 (hd2.trans_lt hr1)).2
    refine ⟨hQt, hQ't, ⟨c, j', j'', τ', τ'', hj', hj'', ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift hj.2.1 hj'.2.1 hc) hc', ?_⟩,
      fun i => ?_⟩
    · rw [if_neg Bool.false_ne_true, hr]
      exact hult.trans (max_le hd hd2)
    · obtain ⟨vb1, c1, h1P, h1Q, hc1⟩ := htilt i
      obtain ⟨vb3, c3, h3P, h3R, hc3⟩ := htP i
      rw [if_neg Bool.false_ne_true] at hc1 hc3
      obtain ⟨u, hu, hu1⟩ := ClosedOpenMoves.exists_eq_mul_valuation_eq_one_of_valuation_eq V (hValuationEqOfIsTilt K' p O V hCy P _ _ _ h1P h3P)
      obtain ⟨w, hw, hw1⟩ := ClosedOpenMoves.exists_mul_eq_one_of_valuation_eq_one V hc1
      refine ⟨vb1 * c1, w * u * c3, h1Q, ?_, ?_⟩
      · have e : vb1 * c1 * (w * u * c3) = vb3 * c3 := by rw [hu]; linear_combination (vb1 * u * c3) * hw
        rw [e]; exact h3R
      · rw [if_neg Bool.false_ne_true, map_mul, map_mul, hw1, hu1, hc3, one_mul, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ReductionsToLocalTilt
