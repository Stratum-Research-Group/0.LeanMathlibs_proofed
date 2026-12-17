import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def BoundaryContainsParameters {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j m : ℕ} (F : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j) (t : Fin m → Λ) : Prop :=
  ∀ R ∈ F.X, ∀ i, algebraMap Λ K (t i) ∈ F.π R

structure InvertibleBoundaryVariety (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] (j pb : ℕ) {m : ℕ} (t : Fin m → Λ)
    extends Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j where
  pe : toEquivariantBoundaryVariety.p = pb
  algebraMap_mem_boundaryIdeal : BoundaryContainsParameters toEquivariantBoundaryVariety t
  pinv : ∀ R ∈ toEquivariantBoundaryVariety.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPrincipalAt toEquivariantBoundaryVariety.π R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
