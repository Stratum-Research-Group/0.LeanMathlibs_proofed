import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.BlowupSequenceRelations
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.AffineSpaceCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothCoordinateCodimension
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.EmbeddedResolutionRule
universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution

structure ClosedEmbeddingIntoAffineSpace {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) where
  codimBound : ℕ
  dim : ℕ
  toAffine : G.ambient ⟶ affineSpaceIndexedBy k (ULift.{u} (Fin dim))
  one_le_codimBound : 1 ≤ codimBound
  one_le_dim : 1 ≤ dim
  isClosedImmersion_toAffine : AlgebraicGeometry.IsClosedImmersion toAffine
  toAffine_comp : toAffine ≫ affineSpaceIndexedByToSpec k (ULift.{u} (Fin dim)) = G.ambientStruct
  locallyConstCodim :
    HasSmoothCoordCodim (affineSpaceIndexedByToSpec k (ULift.{u} (Fin dim))) toAffine codimBound

namespace ClosedEmbeddingIntoAffineSpace

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : EmbeddingDatum k Y p}

instance instIsClosedImmersionToAffine (P : ClosedEmbeddingIntoAffineSpace G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.isClosedImmersion_toAffine

end ClosedEmbeddingIntoAffineSpace

def EmbeddedResolutionRule.IsIndependentOfPresentedEmbedding (R : EmbeddedResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : EmbeddingDatum k Y p),
    ClosedEmbeddingIntoAffineSpace D → ClosedEmbeddingIntoAffineSpace D' →
    (R k Y p D).Isomorphic (R k Y p D')

end Desingularization.LogResolution.CharZeroEmbeddedResolution

end
