import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

def IsLocallyPrincipalNonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupAlong {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsLocallyPrincipalNonZeroDivisor (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsLocallyPrincipalNonZeroDivisor (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

structure Variety (k : Type u) [Field k] where
  X : Scheme.{u}
  s : X ⟶ Spec (CommRingCat.of k)
  reduced : IsReduced X
  separated : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s

structure TowerOfBlowups (X : Scheme.{u}) where
  Y : ℕ → Scheme.{u}
  p : ∀ i, Y i ⟶ X
  π : ∀ i, Y (i + 1) ⟶ Y i
  c : ∀ i, (Y i).IdealSheafData
  p_zero : IsIso (p 0)
  π_p : ∀ i, π i ≫ p i = p (i + 1)
  blowup : ∀ i, IsBlowupAlong (π i) (c i)

def IsNormalCrossingsAt (X : Scheme.{u}) {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (_ : IsRegularLocalRing (X.presheaf.stalk x)) (m : ℕ) (z : Fin m → X.presheaf.stalk x),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal _ ∧
    ringKrullDim (X.presheaf.stalk x) = m ∧
    (∃ σ : {n : ι // x ∈ B n} → Fin m, Function.Injective σ ∧
      ∀ (n : {n : ι // x ∈ B n}) (x' : X) (h : x' ⤳ x),
        x' ∈ B n.1 ↔ ¬ IsUnit (X.presheaf.stalkSpecializes h (z (σ n)))) ∧
    (∃ (U : X.affineOpens) (f : Γ(X, U.1)),
      x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}) ∧
    ∀ x' : X, x' ⤳ x → x' ∈ (I.support : Set X) → ∃ n, x' ∈ B n

structure ColoredTower (X : Scheme.{u}) extends TowerOfBlowups X where
  B : ∀ i, ℕ → Set (Y i)

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
