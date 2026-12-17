import Desingularization.WeakFactorization.FactorizationWithBoundary
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.WeakFactorization.Specialization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace (R : Type u) [CommRing R] (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

noncomputable def projectiveSpace.toSpec (R : Type u) [CommRing R] (N : ℕ) : projectiveSpace R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)))

def AreBirationalOver {S X X' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S) : Prop :=
  ∃ (U : X.Opens) (U' : X'.Opens) (e : (U : Scheme.{u}) ≅ (U' : Scheme.{u})),
    (U : Set X).Nonempty ∧ e.hom ≫ U'.ι ≫ f' = U.ι ≫ f

def IsSmoothProjective {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  Smooth f ∧ ∃ (N : ℕ) (j : X ⟶ projectiveSpace R N), IsClosedImmersion j ∧ j ≫ projectiveSpace.toSpec R N = f

def BirationalFibersSpecialize : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type u) [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra.FiniteType k R]
    (X X' : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R))
    [IsIntegral X] [IsIntegral X'], IsSmoothProjective f → IsSmoothProjective f' → AreBirationalOver f f' →
    ∀ c : Spec (CommRingCat.of R), IsIntegral (f.fiber c) → IsIntegral (f'.fiber c) →
      AreBirationalOver (f.fiberToSpecResidueField c) (f'.fiberToSpecResidueField c)

def BirationalFibersSpecializeOfWeakFactorization : Prop := Desingularization.WeakFactorization.WeakFactorizationWithBoundary.{u} → BirationalFibersSpecialize.{u}

end Desingularization.WeakFactorization.Specialization
