import Mathlib
import Desingularization.HironakaResolution.Blowup.StrictTransform
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

universe u
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
namespace Hironaka

def IsControlledTransform {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) : Prop :=
  Desingularization.Blowup.exceptionalIdeal f Z * J' = J.comap f

theorem isControlledTransform_iff {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) :
    IsControlledTransform f Z J J' ↔ Desingularization.Blowup.exceptionalIdeal f Z * J' = J.comap f := Iff.rfl

end Hironaka
