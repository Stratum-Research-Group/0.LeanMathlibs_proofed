import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.SingleBlowup.BlowupResolutions

def IsLocallyGeneratedByNonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupAlong {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsLocallyGeneratedByNonZeroDivisor (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsLocallyGeneratedByNonZeroDivisor (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def IsSimpleNormalCrossingsComplement (W : Scheme.{u}) (V : W.Opens) : Prop :=
  ∀ w : W, ∃ (_ : IsRegularLocalRing (W.presheaf.stalk w)) (m : ℕ) (z : Fin m → W.presheaf.stalk w)
    (S : Finset (Fin m)), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (W.presheaf.stalk w) = m ∧
    ∀ (w' : W) (h : w' ⤳ w), w' ∈ V ↔ IsUnit (W.presheaf.stalkSpecializes h (∏ i ∈ S, z i))

end Desingularization.SingleBlowup.BlowupResolutions
