import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.BallRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.HomogeneousNormAlongOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRestrictionToOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem windowProposition_of_existsStrictChart (hFN : FiniteNormalization Λ) (hM : ModelProperties Λ) (hR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hSome : WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) :
    ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  windowProposition_of_ballRestrictsToOpen Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN)
    (ballRestrictsToOpenOfBase_of_existsLiftNear hR hM hZ hX p κ red s t φ) (homogeneousNormConstAlongOpenMoves Λ) hSome hT

theorem torusWindowProposition_of_existsStrictChart (hFN : FiniteNormalization Λ) (hM : ModelProperties Λ) (hR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) :
    ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  torusWindowProposition_of_ballRestrictsToOpen Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN)
    (ballRestrictsToOpenOfBase_of_existsLiftNear hR hM hZ hX p κ red s t φ) hT

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
