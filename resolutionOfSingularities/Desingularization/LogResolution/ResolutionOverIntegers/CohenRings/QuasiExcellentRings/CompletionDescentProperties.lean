import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

noncomputable abbrev specMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

def IsRegularStalkPullbackIff : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B],
    IsRegularAlgebra A B → ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType b]
      (x : ↑(pullback b (specMap A B))),
      IsRegularLocalRing ((pullback b (specMap A B)).presheaf.stalk x) ↔
        IsRegularLocalRing (S'.presheaf.stalk ((pullback.fst b (specMap A B)).base x))

def IsReducedPullbackOfIsRegularAlgebra : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B],
    IsRegularAlgebra A B → ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType b],
      IsReduced S' → IsReduced (pullback b (specMap A B))

def IdealSheafDescendsAlongCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (S' : Scheme.{u})
    (b : S' ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType b]
    (JX : (pullback b (specMap A (LocalCompletion A))).IdealSheafData),
    (JX.support : Set ↑(pullback b (specMap A (LocalCompletion A)))) ⊆
        (pullback.snd b (specMap A (LocalCompletion A))).base ⁻¹' {closedPoint (LocalCompletion A)} →
      ∃ J₀ : S'.IdealSheafData, J₀.comap (pullback.fst b (specMap A (LocalCompletion A))) = JX

def StalkMapHasRegularLocalFibersOfPullback : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B],
    IsRegularAlgebra A B → ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType b]
      (x : ↑(pullback b (specMap A B))) (Q : Ideal ((pullback b (specMap A B)).presheaf.stalk x))
      [Q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime Q ⧸
        (Q.comap ((pullback.fst b (specMap A B)).stalkMap x).hom).map
          ((algebraMap _ (Localization.AtPrime Q)).comp ((pullback.fst b (specMap A B)).stalkMap x).hom))

def HasRegularLocalFibers {C D : Type u} [CommRing C] [CommRing D] (φ : C →+* D) : Prop :=
  ∀ (Q : Ideal D) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q ⧸
    (Q.comap φ).map ((algebraMap D (Localization.AtPrime Q)).comp φ))

def HasRegularLocalFibersOfPushout : Prop :=
  ∀ (A B R T : Type u) [CommRing A] [CommRing B] [CommRing R] [CommRing T] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [Algebra A R] [Algebra.FiniteType A R] (f : R →+* T) (β : B →+* T),
    IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom f) (CommRingCat.ofHom β) →
    IsRegularAlgebra A B → HasRegularLocalFibers f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
