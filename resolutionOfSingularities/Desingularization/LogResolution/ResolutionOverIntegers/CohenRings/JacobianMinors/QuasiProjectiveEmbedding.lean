import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AmbientEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ResolutionHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
universe u

theorem quasiProjectiveEmbeddingForAllBases (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.QuasiProjectiveEmbeddingForAllBases p κ :=
  fun Λ _ _ red _ _ s t φ => existsAmbientEmbeddingSameCharts Λ p κ red s t φ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
