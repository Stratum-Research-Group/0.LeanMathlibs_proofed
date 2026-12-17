import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def RegularIffFreeDifferentials : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime],
    IsRegularLocalRing (Localization.AtPrime p) ↔
      Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k]

def FreeDifferentialsSmoothAscent : Prop :=
  ∀ (k A B : Type u) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [Algebra.Smooth A B] (q : Ideal B) [q.IsPrime],
    Module.Free (Localization.AtPrime q) Ω[Localization.AtPrime q⁄k] ↔
      Module.Free (Localization.AtPrime (q.comap (algebraMap A B)))
        Ω[Localization.AtPrime (q.comap (algebraMap A B))⁄k]

def RegularIffRegularUnderSmooth : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X Y : Scheme.{u}) (sX : X ⟶ Spec (CommRingCat.of k))
    (sY : Y ⟶ Spec (CommRingCat.of k)) [IsReduced X] [IsReduced Y] [LocallyOfFiniteType sX]
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [Smooth f], f ≫ sY = sX →
    ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ↔ IsRegularLocalRing (Y.presheaf.stalk (f x))

def RegularLocusOpen : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)) [IsReduced X]
    [LocallyOfFiniteType s], IsOpen {x : X | IsRegularLocalRing (X.presheaf.stalk x)}

def ReducedOfSmoothOverReduced : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [Smooth f] [IsReduced Y], IsReduced X

def BlowupFlatBaseChange : Prop :=
  ∀ (X X' Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData) (f : X' ⟶ X) [Flat f],
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I → Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong (pullback.snd π f) (I.comap f)

def BlowupOfReducedIsReducedAndDense : Prop :=
  ∀ (X Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I → IsReduced X →
    IsReduced Z ∧ Dense (π ⁻¹' (I.support : Set X)ᶜ)

def FlatBaseChangeMinimalPrimesSupport : Prop :=
  ∀ (A A' M : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A'] [IsNoetherianRing A']
    [AddCommGroup M] [Module A M] (p : Ideal A) [p.IsPrime] (N : ℕ),
    (∀ a ∈ p ^ N, ∀ m : M, a • m = 0) → (∀ s ∉ p, Function.Bijective (fun m : M => s • m)) →
    IsReduced (p.ResidueField ⊗[A] A') →
    ∀ x : A' ⊗[A] M, (∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, ∃ s ∉ Q, s • x = 0) → x = 0

def KernelFlatBaseChangeAffine : Prop :=
  ∀ (Z Y Y' : Scheme.{u}) (f : Z ⟶ Y) [IsAffineHom f] (g : Y' ⟶ Y) [Flat g],
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g)

def IdealSheafInfComapFlat : Prop :=
  ∀ (Y Y' : Scheme.{u}) (g : Y' ⟶ Y) [Flat g] (I I' : Y.IdealSheafData),
    (I ⊓ I').comap g = I.comap g ⊓ I'.comap g

def FlatMinimalPointCriterion : Prop :=
  ∀ (X X' : Scheme.{u}) (f : X' ⟶ X) [Flat f] (S : Set X) (x' : X'),
    ((f x' ∈ S ∧ ∀ y ∈ f ⁻¹' S, y ⤳ x' → y = x') ↔
      ((f x' ∈ S ∧ ∀ y ∈ S, y ⤳ f x' → y = f x') ∧ ∀ y : X', f y = f x' → y ⤳ x' → y = x'))

end Desingularization.FunctorialResolution.Ingredients
