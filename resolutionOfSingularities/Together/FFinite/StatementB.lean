import Mathlib
import Desingularization.Statements
import Together.FFinite.Statement

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.FFinite

def FFiniteNoetherianOfSpec : Prop :=
  ∀ (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p],
    (frobenius A p).Finite → FFiniteNoetherian (Spec (CommRingCat.of A))

def FFiniteNoetherianOfLocallyOfFiniteType : Prop :=
  ∀ (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p], (frobenius R p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f], FFiniteNoetherian X

def FFiniteNoetherianOfAffineCover : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u}),
    (∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ FFiniteRing Γ(X, U.1) p) → FFiniteNoetherian X

end Together.FFinite
