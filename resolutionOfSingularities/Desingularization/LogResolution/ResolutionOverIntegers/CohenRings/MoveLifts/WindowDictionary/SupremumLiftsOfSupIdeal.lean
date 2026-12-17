import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPropositionOfConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowDataOfTiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RefinedTiltPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SupremumAsIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StableIdealLiftsOfSupremumLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdealLiftsOfRefinedTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumLiftsOfBallConstantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormOfPullbackToTiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

theorem tiltSupremumLifts_of_supIdeal_of_supBall (hQ : SupIdealForAllBases.{u}) (hB : SupBallForAllBases.{u}) (hT : TiltSupremumLiftsOfMoveRefinement.ExistsTiltIdealNormEqPowOfBallConstant.{u}) :
    TiltSupremumLifts.{u} :=
  TiltSupremumLiftsOfMoveRefinement.tiltSupremumLifts_of_existsPullbackIdealNormEq (fun p _ Λ κ _ _ _ _ red _ _ s t φ => hQ Λ p κ red s t φ)
    (fun p _ Λ κ _ _ _ _ red _ _ s t φ => hB Λ p κ red s t φ) hT ProductPullbackNormAndSncPrincipal.idealNorm_pullback_tiltFrame

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
