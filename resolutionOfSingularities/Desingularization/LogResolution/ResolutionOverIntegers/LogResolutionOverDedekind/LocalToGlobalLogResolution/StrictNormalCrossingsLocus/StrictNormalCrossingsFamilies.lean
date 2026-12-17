import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalLogResolutionWithDivisorsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def ExistsIrreducibleComponentList : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] (B : TopologicalSpace.Closeds X),
    ∃ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds X), IsIrreducibleComponentList (B : Set X) V

def StrictNormalCrossingsFamilyIffOfIrreducibleComponents : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (B : TopologicalSpace.Closeds X) (q : ℕ)
    (V : Fin q → TopologicalSpace.Closeds X), IsIrreducibleComponentList (B : Set X) V →
    ∀ x : X, IsStrictNormalCrossingsFamilyAt X V x ↔ AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x

def StrictNormalCrossingsAtIffOfIsIsoStalkMap : Prop :=
  ∀ (Y X : Scheme.{u}) [IsLocallyNoetherian Y] [IsLocallyNoetherian X] (h : Y ⟶ X) (B : TopologicalSpace.Closeds X) (y : Y),
    IsIso (h.stalkMap y) →
    (AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds h B)) y ↔
      AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) (h.base y))

def IsOpenStrictNormalCrossingsLocusOfQuasiExcellent : Prop :=
  ∀ (X Y : Scheme.{u}) [IsNoetherian X] (f : Y ⟶ X) [LocallyOfFiniteType f], CohenStructureAndGRings.IsLocallyQuasiExcellent X →
    ∀ B : TopologicalSpace.Closeds Y, IsOpen {y : Y | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) y}

def LocalStrictNormalCrossingsResolution (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (S : Scheme.{u}) (b : S ⟶ Spec (CommRingCat.of A)) (I : (Spec (CommRingCat.of A)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b I → IsReduced S →
    ∀ (B : TopologicalSpace.Closeds S), CohenStructureAndGRings.nonRegularLocus S ⊆ B → interior (B : Set S) = ∅ → closedFiber b ⊆ B →
      (∃ E : S.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E ∧ (E.support : Set S) = B) →
      (∀ x : S, x ∉ closedFiber b → AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x) →
      ∃ (J : S.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ S),
        (J.support : Set S) ⊆ closedFiber b ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧
          ∀ w : W, AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π B)) w

def LocalStrictNormalCrossingsResolutionOfLocalLogResolution : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], LocalLogResolution.{u} A → LocalStrictNormalCrossingsResolution.{u} A

def LocalLogResolutionOfLocalStrictNormalCrossingsResolution : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], LocalStrictNormalCrossingsResolution.{u} A → LocalLogResolution.{u} A

def StrictNormalCrossingsFamilyRegularBaseChange : Prop :=
  ∀ (R O : Type u) [CommRing R] [CommRing O] [IsNoetherianRing R] [IsNoetherianRing O] [Algebra R O], CohenStructureAndGRings.IsRegularAlgebra R O →
    ∀ (Y Y' : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of R)) (g : Y' ⟶ Y) (h : Y' ⟶ Spec (CommRingCat.of O)),
      IsPullback g h f (Spec.map (CommRingCat.ofHom (algebraMap R O))) → LocallyOfFiniteType f →
    ∀ (q : ℕ) (L : Fin q → TopologicalSpace.Closeds Y) (y' : Y'),
      IsStrictNormalCrossingsFamilyAt Y' (fun i => preimageCloseds g (L i)) y' ↔ IsStrictNormalCrossingsFamilyAt Y L (g.base y')

def MapMaximalIdealCompletionAndResidueSurjective : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    Ideal.map (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal A) = maximalIdeal (CohenStructureAndGRings.LocalCompletion A) ∧
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal (CohenStructureAndGRings.LocalCompletion A))).comp (algebraMap A (CohenStructureAndGRings.LocalCompletion A)))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
