import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup

def IsEffectiveCartierIdeal {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupAlong {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartierIdeal (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsEffectiveCartierIdeal (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup
