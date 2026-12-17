import Mathlib
open AlgebraicGeometry CategoryTheory TensorProduct
universe u
namespace Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions

def IsLocallyPrincipalByNonZeroDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowupByUniversalProperty {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsLocallyPrincipalByNonZeroDivisor (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), IsLocallyPrincipalByNonZeroDivisor (I.comap g) → ∃! h : W ⟶ X', h ≫ π = g

def IsRegularParameterSystem (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def IsStrictNormalCrossingsIdeal {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularParameterSystem (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def FibersGeometricallyRegular (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (K : Type u) [Field K] [Algebra P.ResidueField K] [Algebra A K]
    [IsScalarTower A P.ResidueField K], (⊤ : IntermediateField P.ResidueField K).FG →
    IsNoetherianRing (B ⊗[A] K) ∧
      ∀ (Q : Ideal (B ⊗[A] K)) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)

def IsQuasiExcellentCommRing (A : Type u) [CommRing A] : Prop :=
  IsNoetherianRing A ∧
  (∀ (P : Ideal A) [P.IsPrime],
    Module.Flat (Localization.AtPrime P)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) ∧
    FibersGeometricallyRegular (Localization.AtPrime P)
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))) ∧
  (∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsOpen {Q : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime Q.asIdeal)})

def IsLocallyQuasiExcellent (X : Scheme.{u}) : Prop := ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ IsQuasiExcellentCommRing Γ(X, U.1)

def ResidueFieldsFFinite (X : Scheme.{u}) : Prop :=
  ∀ (x : X) (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], (frobenius (X.residueField x) p).Finite

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def HasLogResolution (X : Scheme.{u}) (B : TopologicalSpace.Closeds X) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), (J.support : Set X) ⊆ B ∧ IsBlowupByUniversalProperty π J ∧
    (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧
    IsStrictNormalCrossingsIdeal (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩)

noncomputable def stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)

def IsStrictNormalCrossingsIdealAt {Y : Scheme.{u}} (D : Y.IdealSheafData) (y : Y) : Prop :=
  IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularParameterSystem (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def HasStrictLogResolution (X : Scheme.{u}) (B : TopologicalSpace.Closeds X) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), (J.support : Set X) ⊆ B ∧ IsBlowupByUniversalProperty π J ∧
    (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧
    IsStrictNormalCrossingsIdeal (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩) ∧
    (∀ x : X, IsStrictNormalCrossingsIdealAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), stalkIdeal J x = Ideal.span {f}) ∧
    ∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsIdealAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧ IsIso (π ∣_ U)

def ExistsStrictLogResolution : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsLocallyQuasiExcellent X → IsReduced X → ResidueFieldsFFinite X →
    ∀ B : TopologicalSpace.Closeds X, nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ → HasStrictLogResolution X B

end Desingularization.LogResolution.ResolutionStatements.Formulation.Resolution.Definitions
