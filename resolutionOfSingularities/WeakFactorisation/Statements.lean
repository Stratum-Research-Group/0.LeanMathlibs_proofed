import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace WeakFactorisation

def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartier (I.comap π) ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartier (I.comap g) → ∃! h : T ⟶ X', h ≫ π = g

def IsRegular (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def IsRegularSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def IsStrictNormalCrossingsAt {Y : Scheme.{u}} (D : Y.IdealSheafData) (y : Y) : Prop :=
  IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsStrictNormalCrossings {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsStrictNormalCrossingsAt D y

def preimageCloseds {X X' : Scheme.{u}} (f : X' ⟶ X) (Z : TopologicalSpace.Closeds X) :
    TopologicalSpace.Closeds X' :=
  ⟨f.base ⁻¹' (Z : Set X), IsClosed.preimage f.base.hom.continuous Z.2⟩

def HasSNCWithAt {Y : Scheme.{u}} (E K : Y.IdealSheafData) (y : Y) : Prop :=
  IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J₁ J₂ : Finset (Fin n)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        E.ideal U = Ideal.span {∏ i ∈ J₁, f i} ∧ K.ideal U = Ideal.span (f '' (J₂ : Set (Fin n)))

def IsSNCCentre {Y : Scheme.{u}} (E K : Y.IdealSheafData) : Prop :=
  ∀ y ∈ (K.support : Set Y), HasSNCWithAt E K y

def IsSNCCentreBlowup {V V' : Scheme.{u}} (g : V' ⟶ V) (Dv : TopologicalSpace.Closeds V) (O : Set V) : Prop :=
  ∃ K : V.IdealSheafData, IsBlowup g K ∧ IsSNCCentre (Scheme.IdealSheafData.vanishingIdeal Dv) K ∧
    (K.support : Set V) ∩ O = ∅

def IsSpaceOver {X : Scheme.{u}} {k : Type u} [Field k] (s : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsReduced X ∧ IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

def IsBirationalMorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ W : Y.Opens, Dense (W : Set Y) ∧ Dense (f.base ⁻¹' (W : Set Y)) ∧ IsIso (f ∣_ W)

def IsWeakFactorisation {X₁ X₂ : Scheme.{u}} (φ : X₁ ⟶ X₂) (I : X₂.IdealSheafData)
    (D₂ : TopologicalSpace.Closeds X₂) : Prop :=
  ∃ (l : ℕ) (V : Fin (l + 1) → Scheme.{u}) (v : ∀ i, V i ⟶ X₂),
    (∃ e : V 0 ≅ X₁, e.hom ≫ φ = v 0) ∧ IsIso (v (Fin.last l)) ∧
    (∀ i, IsRegular (V i)) ∧
    (∀ i, ∃ J : X₂.IdealSheafData,
      (J.support : Set X₂) ⊆ (D₂ : Set X₂) ∪ (I.support : Set X₂) ∧ IsBlowup (v i) J) ∧
    ∀ i : Fin l,
      (∃ g : V i.succ ⟶ V i.castSucc, g ≫ v i.castSucc = v i.succ ∧
        IsStrictNormalCrossings
          (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v i.castSucc) D₂)) ∧
        IsSNCCentreBlowup g (preimageCloseds (v i.castSucc) D₂)
          ((v i.castSucc).base ⁻¹' ((D₂ : Set X₂) ∪ (I.support : Set X₂))ᶜ)) ∨
      (∃ g : V i.castSucc ⟶ V i.succ, g ≫ v i.succ = v i.castSucc ∧
        IsStrictNormalCrossings
          (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (v i.succ) D₂)) ∧
        IsSNCCentreBlowup g (preimageCloseds (v i.succ) D₂)
          ((v i.succ).base ⁻¹' ((D₂ : Set X₂) ∪ (I.support : Set X₂))ᶜ))

def WeakFactorisationPerfectWithBoundary : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X₂ : Scheme.{u}) (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (X₁ : Scheme.{u}) (φ : X₁ ⟶ X₂)
    (I : X₂.IdealSheafData) (D₂ : TopologicalSpace.Closeds X₂),
    IsSpaceOver s₂ → IsRegular X₂ → IsSpaceOver (φ ≫ s₂) → IsRegular X₁ →
    IsBlowup φ I → IsBirationalMorphism φ →
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal D₂) →
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds φ D₂)) →
    IsWeakFactorisation φ I D₂

def WeakFactorisationPerfect : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X₂ : Scheme.{u}) (s₂ : X₂ ⟶ Spec (CommRingCat.of k)) (X₁ : Scheme.{u}) (φ : X₁ ⟶ X₂)
    (I : X₂.IdealSheafData),
    IsSpaceOver s₂ → IsRegular X₂ → IsSpaceOver (φ ≫ s₂) → IsRegular X₁ →
    IsBlowup φ I → IsBirationalMorphism φ →
    IsWeakFactorisation φ I ⊥

end WeakFactorisation
