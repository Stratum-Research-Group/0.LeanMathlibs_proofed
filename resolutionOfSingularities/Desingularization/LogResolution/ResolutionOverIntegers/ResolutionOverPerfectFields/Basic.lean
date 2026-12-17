import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpaceOfDim (R : Type u) [CommRing R] (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

noncomputable def projectiveSpaceOfDim.toSpec (R : Type u) [CommRing R] (N : ℕ) : projectiveSpaceOfDim R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)))

def IsQuasiProjectiveOver {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) :
    Prop :=
  ∃ (N : ℕ) (j : X ⟶ projectiveSpaceOfDim R N), IsImmersion j ∧ j ≫ projectiveSpaceOfDim.toSpec R N = f

def IsProjectiveOver {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (N : ℕ) (j : X ⟶ projectiveSpaceOfDim R N), IsClosedImmersion j ∧ j ≫ projectiveSpaceOfDim.toSpec R N = f

def IsRegularScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def regularLocus (X : Scheme.{u}) : Set X := {x | IsRegularLocalRing (X.presheaf.stalk x)}

def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def natCastZeroLocus (X : Scheme.{u}) (n : ℕ) : Set X := X.zeroLocus (U := ⊤) {(n : Γ(X, ⊤))}

def IsBirational {W X : Scheme.{u}} (c : W ⟶ X) : Prop :=
  ∃ V : X.Opens, Dense (V : Set X) ∧ Dense (c ⁻¹ᵁ V : Set W) ∧ IsIso (c ∣_ V)

def IsNormalizedBlowup {W X : Scheme.{u}} (ν : W ⟶ X) (J : X.IdealSheafData) : Prop :=
  IsNormalScheme W ∧ ∃ (X' : Scheme.{u}) (b : X' ⟶ X) (c : W ⟶ X'),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J ∧ c ≫ b = ν ∧ IsFinite c ∧ IsBirational c

end Desingularization.LogResolution.ExistenceOfResolution
