import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

def QuasiExcellentOfFiniteTypeCompleteDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (ResidueField O) p], IsAdicComplete (maximalIdeal O) O → IsFrobeniusFinite p (ResidueField O) →
    ∀ (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B], IsQuasiExcellentCommRing B

def regularLocus (A : Type u) [CommRing A] : Set (PrimeSpectrum A) :=
  {Q | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)}

def NagataCriterionOpenRegularLocus : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A],
    (∀ (P : Ideal A) [P.IsPrime], ∃ U : Set (PrimeSpectrum (A ⧸ P)), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus (A ⧸ P)) →
    IsOpen (regularLocus A)

def OpenRegularLocusOfFiniteTypeOverCompleteDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (ResidueField O) p], IsAdicComplete (maximalIdeal O) O → IsFrobeniusFinite p (ResidueField O) → HasOpenRegularLocusOfFiniteType O

def IsGeometricallyRegularFiber (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra P.ResidueField K] [Algebra A K]
    [IsScalarTower A P.ResidueField K], (⊤ : IntermediateField P.ResidueField K).FG →
    IsNoetherianRing (B ⊗[A] K) ∧
      ∀ (Q : Ideal (B ⊗[A] K)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def IsRegularFiber (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime] : Prop :=
  ∀ (Q : Ideal (B ⊗[A] P.ResidueField)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def FormalFiberGeometricallyRegularQuotientIff : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A) [IsLocalRing (A ⧸ I)]
    (P : Ideal (A ⧸ I)) [P.IsPrime],
    IsGeometricallyRegularFiber (A ⧸ I) (CohenStructureAndGRings.LocalCompletion (A ⧸ I)) P ↔ IsGeometricallyRegularFiber A (CohenStructureAndGRings.LocalCompletion A) (P.comap (Ideal.Quotient.mk I))

def FormalFiberRegularOfCharZeroPolynomialDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (ResidueField O) p] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) O)) [P.IsPrime] (J : Ideal (Localization.AtPrime P)) [J.IsPrime],
    CharZero J.ResidueField →
      IsRegularFiber (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) J

def GeometricallyRegularOfRegularFiberCharZero : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing B] (P : Ideal A) [P.IsPrime],
    CharZero P.ResidueField → IsRegularFiber A B P → IsGeometricallyRegularFiber A B P

def RegularFiberOfRegularLocalizationQuotients : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime],
    (∀ (Q' : Ideal B) [Q'.IsPrime], Q'.comap (algebraMap A B) = P →
      IsRegularLocalRing (Localization.AtPrime Q' ⧸
        P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))) →
    IsRegularFiber A B P

def JacobianCriterionAtCharZeroPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (ResidueField O) p] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) O)) [J.IsPrime],
    CharZero J.ResidueField →
    ∃ (h : ℕ) (y : Fin h → MvPolynomial (Fin n) O) (i : Fin h → Fin n), (∀ j, y j ∈ J) ∧
      (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J)) =
        J.map (algebraMap _ (Localization.AtPrime J)) ∧
      (Matrix.of fun k j => MvPolynomial.pderiv (i k) (y j)).det ∉ J

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
