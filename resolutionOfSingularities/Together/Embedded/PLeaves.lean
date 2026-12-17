import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

def StalkGeneratorSpreads : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (K : Y.IdealSheafData) (U : Y.affineOpens) (y : Y)
    (hy : y ∈ U.1) (h : Γ(Y, U.1)),
    idealAt K y = Ideal.span {Y.presheaf.germ U.1 y hy h} →
    ∃ t : Γ(Y, U.1), y ∈ Y.basicOpen t ∧
      K.ideal (Y.affineBasicOpen t) = Ideal.span {Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op h}

def SncChartRestrictsToBasicOpen : Prop :=
  ∀ (Y : Scheme.{u}) (D : Y.IdealSheafData) (y : Y) (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(Y, U.1)) (S : Finset (Fin n)),
    IsRegularSystemOfParameters (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) →
    D.ideal U = Ideal.span {∏ i ∈ S, f i} →
    ∀ (t : Γ(Y, U.1)) (ht : y ∈ Y.basicOpen t),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ (Y.basicOpen t) y ht
            (Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op (f i))) ∧
        D.ideal (Y.affineBasicOpen t) =
          Ideal.span {∏ i ∈ S, Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op (f i)}

def SncAtOfEqOnOpen : Prop :=
  ∀ (Y : Scheme.{u}) (B B' : TopologicalSpace.Closeds Y) (V : Y.Opens),
    (B : Set Y) ∩ V = (B' : Set Y) ∩ V →
    ∀ y ∈ V, IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) y →
      IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B') y

def SncAtTransport : Prop :=
  ∀ (Y₁ Y : Scheme.{u}) (φ : Y₁ ⟶ Y) (V : Y.Opens), IsIso (φ ∣_ V) →
    ∀ (B₁ : TopologicalSpace.Closeds Y₁) (B : TopologicalSpace.Closeds Y),
      (∀ z ∈ φ ⁻¹ᵁ V, z ∈ (B₁ : Set Y₁) ↔ φ.base z ∈ (B : Set Y)) →
      ∀ z ∈ φ ⁻¹ᵁ V,
        (IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B₁) z ↔
          IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) (φ.base z))

def BlowupIsIsoOverInvertibleLocus : Prop :=
  ∀ (Y W : Scheme.{u}) [IsLocallyNoetherian Y] (ρ : W ⟶ Y) (a : Y.IdealSheafData), IsBlowup ρ a →
    ∀ V : Y.Opens, (∀ y ∈ V, IsInvertibleAt a y) → IsIso (ρ ∣_ V)

def FirstBlowupBoundary : Prop :=
  BlowupIsIsoOverInvertibleLocus.{u} →
    ∀ (X X₁ : Scheme.{u}) (π₁ : X₁ ⟶ X) (I : X.IdealSheafData) (E B : TopologicalSpace.Closeds X),
      QEF X → IsReduced X → IsBlowup π₁ I →
      interior (I.support : Set X) = ∅ → interior (E : Set X) = ∅ →
      (B : Set X) = (I.support : Set X) ∪ (E : Set X) ∪ singularLocus X →
      interior (π₁.base ⁻¹' (B : Set X)) = ∅ ∧ singularLocus X₁ ⊆ π₁.base ⁻¹' (B : Set X)

def LocallyMonomialPrincipalizationAssembly : Prop :=
  StalkGeneratorSpreads.{u} → SncChartRestrictsToBasicOpen.{u} → SncAtOfEqOnOpen.{u} → SncAtTransport.{u} →
    BlowupIsIsoOverInvertibleLocus.{u} → FirstBlowupBoundary.{u} → LocallyMonomialPrincipalizationOfMain.{u}

end Together.Embedded
