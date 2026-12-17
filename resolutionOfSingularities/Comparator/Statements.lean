import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RegularLocalRing.Defs

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The definition from Formal Conjectures, revision e1528c85e79cbeb98f16943eeef9079c068c79e7. -/
def Scheme.HasResolution {S X : Scheme.{u}} (sX : X ⟶ S) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsIntegral Y ∧ IsProper f ∧ Smooth (f ≫ sX) ∧ Scheme.BirationalOver f (𝟙 X)

/-- A proper birational resolution by an integral scheme with regular local rings. -/
def Scheme.HasRegularResolution (X : Scheme.{u}) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X),
    IsIntegral Y ∧ IsProper f ∧ (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) ∧
      Scheme.BirationalOver f (𝟙 X)

end AlgebraicGeometry
