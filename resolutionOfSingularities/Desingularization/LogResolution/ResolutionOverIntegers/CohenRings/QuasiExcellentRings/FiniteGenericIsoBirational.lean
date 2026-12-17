import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveNormalizationProperties
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution

def IsBirationalOfFiniteOfGenericIso : Prop :=
  ∀ {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X] (π : X' ⟶ X), IsFinite π →
    (∃ E : Spec X'.functionField ≅ Spec X.functionField,
      E.hom ≫ X.fromSpecStalk (genericPoint X) = X'.fromSpecStalk (genericPoint X') ≫ π) →
    IsBirational π

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
