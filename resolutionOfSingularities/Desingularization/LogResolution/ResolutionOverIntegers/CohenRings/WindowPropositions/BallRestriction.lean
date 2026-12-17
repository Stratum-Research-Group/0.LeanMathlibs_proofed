import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.WindowConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditionsOfConnectedBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem windowProposition_of_ballRestrictsToOpen (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ) (hInv : HomogeneousNormConstAlongOpenMoves Λ)
    (hSome : WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) :
    ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  windowProposition_of_windowConditions Λ p κ red s t φ (windowConditionsOfConnectedBoundary hNF hBall) hInv hSome hT

theorem torusWindowProposition_of_ballRestrictsToOpen (hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ) (hBall : BallRestrictsToOpenOfBase Λ p κ red s t φ)
    (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) : ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  torusWindowProposition_of_windowConditions Λ p κ red s t φ (windowConditionsOfConnectedBoundaryTorus hNF hBall) hT
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
