import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

theorem closedBallEqOfMemOpenBall_of_existsLiftNearOfSeparated [IsLocalRing k] (hBR : ExistsLiftNearOfMemBallOfSeparated k) : ClosedOpenMoves.ClosedBallEqOfMemOpenBall k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig P Q R r hr hP hQ hR hPQ
  have hsep : IsSeparatedSpace F₀.X := isSeparatedSpace_of_isNormalVariety F₀.var
  obtain ⟨c, j, j', τ, τ', hj, hj', hc, hd⟩ := hPQ
  rw [if_pos rfl] at hd
  have hU := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.distIsSymmetricUltrametric V c.n c.S (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap c.n c.S) hAC
  have hr1 : r ≤ 1 := hr.le
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := hd.trans hr
  constructor
  · intro hQR
    obtain ⟨j'', τ'', hj'', hc', hd2⟩ :=
      hBR K K' p O V hAC hCy F₀.π F₀.X hsep _ c Q R j' τ' r false hj' hr1 (fun _ => hr) hQR
    rw [if_neg Bool.false_ne_true] at hd2
    have hsym := (hU c.C j j' j' τ τ' τ' hj.2.1 hj'.2.1 hj'.2.1 hc hc hd1 hd1).1
    have hult := (hU c.C j' j j'' τ' τ τ'' hj'.2.1 hj.2.1 hj''.2.1
      (ClosedMoveSupremum.isNear_symm_of_isLift hj.2.1 hj'.2.1 hc) hc' (hsym ▸ hd1) (hd2.trans_lt hr)).2
    refine ⟨c, j, j'', τ, τ'', hj, hj'', ClosedMoveSupremum.isNear_trans hc hc', ?_⟩
    rw [if_neg Bool.false_ne_true]
    exact hult.trans (max_le (hsym ▸ hd.le) hd2)
  · intro hPR
    obtain ⟨j'', τ'', hj'', hc', hd2⟩ :=
      hBR K K' p O V hAC hCy F₀.π F₀.X hsep _ c P R j τ r false hj hr1 (fun _ => hr) hPR
    rw [if_neg Bool.false_ne_true] at hd2
    have hult := (hU c.C j j' j'' τ τ' τ'' hj.2.1 hj'.2.1 hj''.2.1 hc hc' hd1
      (hd2.trans_lt hr)).2
    refine ⟨c, j', j'', τ', τ'', hj', hj'',
      ClosedMoveSupremum.isNear_trans (ClosedMoveSupremum.isNear_symm_of_isLift hj.2.1 hj'.2.1 hc) hc', ?_⟩
    rw [if_neg Bool.false_ne_true]
    exact hult.trans (max_le hd.le hd2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
