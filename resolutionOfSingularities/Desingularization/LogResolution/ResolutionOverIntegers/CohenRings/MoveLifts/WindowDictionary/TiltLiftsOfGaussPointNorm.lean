import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumLiftsOfSupIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussPointNormOfMoveLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RefinedTiltPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SupremumAsIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

theorem tiltLifts_of_tiltGaussPointNormLe (hQ : SupIdealForAllBases.{u}) (hB : SupBallForAllBases.{u}) (hW : WindowForAllBases.{u}) (hT : TiltSupremumLiftsOfMoveRefinement.ExistsTiltIdealNormEqPowOfBallConstant.{u})
    (hG : TiltGaussPointNormLe.{u}) : TiltStableIdealLifts.{u} ∧ TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u} ∧ TiltSupremumLifts.{u} := by
  have hL : TiltSupremumLifts.{u} := tiltSupremumLifts_of_supIdeal_of_supBall hQ hB hT
  exact ⟨tiltStableIdealLifts_of_tiltSupremumLifts hL hG hW, tiltMonomialIdealLiftsPrincipalOfRefinedTilt, hL⟩

theorem tiltLifts_of_windowForAllBases (hQ : SupIdealForAllBases.{u}) (hB : SupBallForAllBases.{u}) (hW : WindowForAllBases.{u}) (hT : TiltSupremumLiftsOfMoveRefinement.ExistsTiltIdealNormEqPowOfBallConstant.{u}) :
    TiltStableIdealLifts.{u} ∧ TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u} ∧ TiltSupremumLifts.{u} :=
  tiltLifts_of_tiltGaussPointNormLe hQ hB hW hT tiltGaussPointNormLe

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
