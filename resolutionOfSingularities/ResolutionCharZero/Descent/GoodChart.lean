import Mathlib
import ResolutionCharZero.Blowup.SeqRel
import ResolutionCharZero.Coordinates.AffineSpaceCoordinates
import ResolutionCharZero.Coordinates.LocalConstCodim
import ResolutionCharZero.Descent.EmbeddedAlgorithm

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

structure EmbeddingPresentation {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : EmbeddingDatum k Y p) where
  codimBound : ℕ
  dim : ℕ
  toAffine : G.ambient ⟶ affineSpaceIdx k (ULift.{u} (Fin dim))
  one_le_codimBound : 1 ≤ codimBound
  one_le_dim : 1 ≤ dim
  isClosedImmersion_toAffine : AlgebraicGeometry.IsClosedImmersion toAffine
  toAffine_comp : toAffine ≫ affineSpaceIdxStruct k (ULift.{u} (Fin dim)) = G.ambientStruct
  locallyConstCodim :
    LocallyConstCodim (affineSpaceIdxStruct k (ULift.{u} (Fin dim))) toAffine codimBound

namespace EmbeddingPresentation

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)} {G : EmbeddingDatum k Y p}

instance instIsClosedImmersionToAffine (P : EmbeddingPresentation G) :
    AlgebraicGeometry.IsClosedImmersion P.toAffine :=
  P.isClosedImmersion_toAffine

end EmbeddingPresentation

def EmbeddedRule.IsGoodDatumInvariant (R : EmbeddedRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D D' : EmbeddingDatum k Y p),
    EmbeddingPresentation D → EmbeddingPresentation D' →
    (R k Y p D).Equiv (R k Y p D')

end Hironaka

end
