import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowConditionsOfData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.NormalizedBlowupIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem windowProposition_of_windowConditions (hComp : WindowConditionsOfConnectedBoundaryOverBase Λ p κ red s t φ) (hInv : HomogeneousNormConstAlongOpenMoves Λ)
    (hSome : WindowDataExistsOfFrameOverBaseChain Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) :
    ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun h =>
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.windowProposition_of_windowConditions Λ p κ red s t φ (windowConditionsOfWindowData Λ κ) hComp hInv Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hSome hT
    (dominationReductionHypotheses_of_resolutionHypotheses p κ h)

theorem torusWindowProposition_of_windowConditions (hComp : WindowConditionsOfConnectedBoundaryTorus Λ p κ red s t φ) (hT : WindowDataExistsOfTorusFrame Λ p κ red s t φ) :
    ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun h =>
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.torusWindowProposition_of_windowConditions Λ p κ red s t φ (windowConditionsOfWindowData Λ κ) hComp hT (dominationReductionHypotheses_of_resolutionHypotheses p κ h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
