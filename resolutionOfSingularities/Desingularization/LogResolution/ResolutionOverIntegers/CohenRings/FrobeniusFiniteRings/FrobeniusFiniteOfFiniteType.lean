import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteField
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem residueField_fg : ResidueFieldFinitelyGenerated.{u} := by
  intro X Y f _ x
  letI := (f.residueFieldMap x).hom.toAlgebra
  rw [IntermediateField.fg_top_iff]
  exact RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap f x)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
