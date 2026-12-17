import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesFromBall
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.openMovesEqUnitBallPoints_of_movesFormBall {k : Type u} [CommRing k] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithBound k) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithoutBound k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMovesEqUnitBallPoints k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N? l X' hp hb
  cases N? with
  | none => exact hN hloc K K' p O V hac hCy F₀ l X' hp hb
  | some N => exact hS hloc K K' p O V hac hCy F₀ N l X' hp hb

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesFromBall
