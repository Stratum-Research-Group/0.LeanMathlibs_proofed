import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltTubeLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k} {F₀ : EquivariantBoundaryVariety k K 0} {N : ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.seminorm_le_one_of_isRegularOnClosedMoves {P : UntiltPoint V k K' t} {f : K'} (hf : GaussPointExistence.IsRegularOnClosedMoves V N X' P f) {Q : UntiltPoint V k K' t}
    (hQ : IsMove (some N) X' P Q false) : Q.seminorm f ≤ 1 := by
  obtain ⟨R, hR, hc⟩ := hQ.2.1.2.2.1
  exact (hc.2 f (hf Q hQ R hR hc)).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.seminorm_le_supClosedMoves {P : UntiltPoint V k K' t} {f : K'} (hf : GaussPointExistence.IsRegularOnClosedMoves V N X' P f) {Q : UntiltPoint V k K' t}
    (hQ : IsMove (some N) X' P Q false) : Q.seminorm f ≤ GaussPointExistence.supClosedMoves V N X' P f :=
  le_csSup ⟨1, by rintro r' ⟨Q', hQ', rfl⟩; exact seminorm_le_one_of_isRegularOnClosedMoves hf hQ'⟩ ⟨Q, hQ, rfl⟩
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.closedMoveSupEqOpenMoveSup_of_supClosedMovesLeSupOpenMoves [IsLocalRing k] (hRefl : GaussPoint.OpenMoveRefl k) (hCO : GaussPointExistence.SupClosedMovesLeSupOpenMoves k) (hG : ExistsGeneratorsRegularOnClosedMoves k) : ClosedOpenMoves.ClosedMoveSupEqOpenMoveSup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig J hJ P hP
  have hp : F₀.p = p := F₀.pe
  have hReflAtP := hRefl K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig P hP
  obtain ⟨T, hT, hTJ⟩ := hG K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig J hJ P hP
  have hle1 : ∀ Q : UntiltPoint V k K' t, untiltIdealNorm X'.F.X J Q ≤ 1 := fun Q => ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ.1 Q
  have bddC : BddAbove {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ r = untiltIdealNorm X'.F.X J Q} :=
    ⟨1, by rintro r' ⟨Q, -, rfl⟩; exact hle1 Q⟩
  have bddO : BddAbove {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q true ∧ r = untiltIdealNorm X'.F.X J Q} :=
    ⟨1, by rintro r' ⟨Q, -, rfl⟩; exact hle1 Q⟩
  unfold ClosedOpenMoves.supIdealNormOnMoves
  apply le_antisymm
  · refine csSup_le ⟨_, P, GaussPoint.isMove_closed_of_isMove_open hReflAtP, rfl⟩ ?_
    rintro r' ⟨Q, hQ, rfl⟩
    obtain ⟨g, hg, hle⟩ := (hTJ Q hQ).1
    calc untiltIdealNorm X'.F.X J Q ≤ Q.seminorm g := hle
      _ ≤ GaussPointExistence.supClosedMoves V N X' P g := seminorm_le_supClosedMoves (hT g hg) hQ
      _ ≤ GaussPoint.supOpenMoves V N X' P g := hCO K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig P hP g (hT g hg)
      _ ≤ _ := csSup_le ⟨P.seminorm g, P, hReflAtP, rfl⟩ (by
          rintro r' ⟨Q', hQ', rfl⟩
          exact ((hTJ Q' (GaussPoint.isMove_closed_of_isMove_open hQ')).2 g hg).trans (le_csSup bddO ⟨Q', hQ', rfl⟩))
  · exact csSup_le_csSup bddC ⟨_, P, hReflAtP, rfl⟩ (by rintro r' ⟨Q, hQ, rfl⟩; exact ⟨Q, GaussPoint.isMove_closed_of_isMove_open hQ, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum.stableNormEqClosedMoveSup_of_closedMoveSupLeOfSameImage [IsLocalRing k] (hRefl : GaussPoint.OpenMoveRefl k) (hC : ClosedMoveSupLeOfSameImage k) : ClosedOpenMoves.StableNormEqClosedMoveSup k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig J hJ w hw P hP
  have hp : F₀.p = p := F₀.pe
  have hReflAtP := hRefl K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig P (ClosedOpenMoves.mem_untiltTube_of_liesOver hP hw)
  have hle1 : ∀ Q : UntiltPoint V k K' t, untiltIdealNorm X'.F.X J Q ≤ 1 := fun Q => ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ.1 Q
  have bdd : ∀ P' : UntiltPoint V k K' t, BddAbove {r | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P' Q false ∧ r = untiltIdealNorm X'.F.X J Q} :=
    fun _ => ⟨1, by rintro r' ⟨Q, -, rfl⟩; exact hle1 Q⟩
  unfold supIdealNormOverClosedMoves ClosedOpenMoves.supIdealNormOnMoves
  apply le_antisymm
  · refine csSup_le ⟨_, P, P, hP, GaussPoint.isMove_closed_of_isMove_open hReflAtP, rfl⟩ ?_
    rintro r' ⟨P', Q, hP', hQ, rfl⟩
    exact (le_csSup (bdd P') ⟨Q, hQ, rfl⟩).trans (hC K K' p O V κ red eB mt sB t φB hFrobeniusLiftBase hAC hCy F₀ N l X' hbase hbig J hJ w hw P P' hP hP')
  · exact csSup_le_csSup ⟨1, by rintro r' ⟨P', Q, -, -, rfl⟩; exact hle1 Q⟩ ⟨_, P, GaussPoint.isMove_closed_of_isMove_open hReflAtP, rfl⟩
      (by rintro r' ⟨Q, hQ, rfl⟩; exact ⟨P, Q, hP, hQ, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveSupremum
