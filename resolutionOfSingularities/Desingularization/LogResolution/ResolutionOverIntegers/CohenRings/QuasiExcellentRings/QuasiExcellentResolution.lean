import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def ResolvesByBlowup (X : Scheme.{u}) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
    (J.support : Set X) ⊆ nonRegularLocus X ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧ IsRegularScheme W

def IsGeometricallyRegular (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], (⊤ : IntermediateField k K).FG →
    IsNoetherianRing (R ⊗[k] K) ∧
      ∀ (Q : Ideal (R ⊗[k] K)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def HasNoetherianGeometricallyRegularFibers (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (K : Type u) [Field K] [Algebra P.ResidueField K] [Algebra A K]
    [IsScalarTower A P.ResidueField K], (⊤ : IntermediateField P.ResidueField K).FG →
    IsNoetherianRing (B ⊗[A] K) ∧
      ∀ (Q : Ideal (B ⊗[A] K)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def IsRegularAlgebra (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  Module.Flat A B ∧ HasNoetherianGeometricallyRegularFibers A B

def IsGRing (A : Type u) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime],
    IsRegularAlgebra (Localization.AtPrime P)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))

def HasOpenRegularLocusOfFiniteType (A : Type u) [CommRing A] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsOpen {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)}

def IsQuasiExcellentCommRing (A : Type u) [CommRing A] : Prop :=
  IsNoetherianRing A ∧ IsGRing A ∧ HasOpenRegularLocusOfFiniteType A

def IsLocallyQuasiExcellent (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ IsQuasiExcellentCommRing Γ(X, U.1)

def ResolvesByBlowupOfCharZero : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsLocallyQuasiExcellent X → IsReduced X →
    (∀ x : X, CharZero (X.residueField x)) → ResolvesByBlowup X

def HasFrobeniusFiniteResidueFields (X : Scheme.{u}) : Prop :=
  ∀ (x : X) (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], IsFrobeniusFinite p (X.residueField x)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
