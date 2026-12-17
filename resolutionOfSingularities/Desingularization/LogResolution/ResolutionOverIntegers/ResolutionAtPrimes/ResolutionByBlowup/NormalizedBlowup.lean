import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.InvariantLocalCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup

def integralClosureIdeal {A : Type u} [CommRing A] (I : Ideal A) : Set A :=
  {x | IsIntegral (reesAlgebra I) (monomial 1 x : A[X])}

def IsLocallyNormal (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def IsNormalizedBlowup {S W : Scheme.{u}} (π : W ⟶ S) (I : S.IdealSheafData) : Prop :=
  ∃ (B : Scheme.{u}) (b : B ⟶ S) (ν : W ⟶ B), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup.IsBlowupAlong b I ∧ ν ≫ b = π ∧ IsFinite ν ∧
    IsLocallyNormal W ∧ ∃ U : B.Opens, Dense (U : Set B) ∧ IsIso (ν ∣_ U) ∧ Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.IntegralClosurePowerBlowup
