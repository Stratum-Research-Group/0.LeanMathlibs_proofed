import Mathlib
open AlgebraicGeometry CategoryTheory

universe u

def Desingularization.ResolutionOverInfinitePerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Infinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

def Desingularization.ResolutionOverPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)
