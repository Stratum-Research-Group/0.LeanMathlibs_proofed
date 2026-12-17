import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Fiber
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [Smooth f] [IsReduced Y], IsReduced X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupFlatBaseChange : Prop :=
  ∀ (X X' Z : Scheme.{u}) (π : Z ⟶ X) (I : X.IdealSheafData) (f : X' ⟶ X) [Flat f],
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd π f) (I.comap f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatTensorEqZeroOfLocallyZeroAtMinimalPrimes : Prop :=
  ∀ (A A' M : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A'] [IsNoetherianRing A']
    [AddCommGroup M] [Module A M] (p : Ideal A) [p.IsPrime] (N : ℕ),
    (∀ a ∈ p ^ N, ∀ m : M, a • m = 0) → (∀ s ∉ p, Function.Bijective (fun m : M => s • m)) →
    IsReduced (p.ResidueField ⊗[A] A') →
    ∀ x : A' ⊗[A] M, (∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, ∃ s ∉ Q, s • x = 0) → x = 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfAffine : Prop :=
  ∀ (Z Y Y' : Scheme.{u}) (f : Z ⟶ Y) [IsAffineHom f] (g : Y' ⟶ Y) [Flat g],
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafComapInfOfFlat : Prop :=
  ∀ (Y Y' : Scheme.{u}) (g : Y' ⟶ Y) [Flat g] (I I' : Y.IdealSheafData),
    (I ⊓ I').comap g = I.comap g ⊓ I'.comap g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat : Prop :=
  ∀ (X X' : Scheme.{u}) (f : X' ⟶ X) [Flat f] (S : Set X) (x' : X'),
    ((f x' ∈ S ∧ ∀ y ∈ f ⁻¹' S, y ⤳ x' → y = x') ↔
      ((f x' ∈ S ∧ ∀ y ∈ S, y ⤳ f x' → y = f x') ∧ ∀ y : X', f y = f x' → y ⤳ x' → y = x'))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs : Prop :=
  ∀ (Z Y Y' : Scheme.{u}) (f : Z ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (g : Y' ⟶ Y) [Flat g],
    (Scheme.Hom.ker f).comap g = Scheme.Hom.ker (pullback.snd f g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalOfSmooth : Prop :=
  ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [Smooth f] [IsLocallyNoetherian Y], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Y → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange : Prop :=
  ∀ (X X' W : Scheme.{u}) (π : W ⟶ X) (I : X.IdealSheafData) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X],
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (pullback.snd π f) (I.comap f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFromSpecStalk : Prop :=
  ∀ (X : Scheme.{u}) (x : X), Flat (X.fromSpecStalk x)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberReducedOfSmoothBaseChangeSpecStalk : Prop :=
  ∀ (W Y Y' : Scheme.{u}) (c : W ⟶ Y) [Smooth c] (e : W ⟶ Y') (x : Y') (y : Y),
    IsReduced ((pullback.fst e (Y'.fromSpecStalk x) ≫ c).fiber y)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominantOverFiberGenericPoints : Prop :=
  ∀ (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Smooth f] [IsLocallyNoetherian X] (ξ : X)
    (T : Z ⟶ Spec (X.presheaf.stalk ξ)) [LocallyOfFiniteType T] [QuasiCompact T]
    (a : P ⟶ Z) (q : P ⟶ X'), IsPullback a q (T ≫ X.fromSpecStalk ξ) f →
    (∀ z : Z, T z = IsLocalRing.closedPoint (X.presheaf.stalk ξ)) →
    ∀ (ι : Type u) (x : ι → X'), (∀ i, f (x i) = ξ) →
      (∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') →
      ⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i))) = ⊥

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
