import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TorusWindowWithoutLevelIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.WindowProposition
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

theorem windowPropositionWithoutLevelIdeals (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    WindowPropositionWithoutLevelIdeals Λ p κ red s t φ :=
  supremumOnChartForAll.windowProposition Λ p κ red s t φ (RelativeResolutionHypotheses.resolutionHypothesesOfCharP p κ)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
