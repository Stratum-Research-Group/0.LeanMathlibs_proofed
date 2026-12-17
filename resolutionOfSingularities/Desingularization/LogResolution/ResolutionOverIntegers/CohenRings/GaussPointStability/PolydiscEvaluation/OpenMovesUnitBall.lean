import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.MovesFormBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

theorem openMovesEqUnitBallPoints_of_movesFormBall {k : Type u} [CommRing k] [IsLocalRing k] (hS : MovesFormBallOverBase k) (hN : MovesFormBallWithoutBase k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMovesEqUnitBallPoints k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hB hac hCy F₀ N? l X' hb
  cases N? with
  | none => exact hN K K' p O V κ red e mt s t φ hB hac hCy F₀ l X' hb
  | some N => exact hS K K' p O V κ red e mt s t φ hB hac hCy F₀ N l X' hb

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
