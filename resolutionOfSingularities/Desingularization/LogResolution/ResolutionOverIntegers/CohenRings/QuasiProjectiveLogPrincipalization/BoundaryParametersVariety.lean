import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

structure BoundaryContainsParametersVariety (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (j pb : ℕ) {m : ℕ} (t : Fin m → Λ)
    extends Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j where
  pe : toEquivariantBoundaryVariety.p = pb
  boundaryContainsParameters : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters toEquivariantBoundaryVariety t

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
