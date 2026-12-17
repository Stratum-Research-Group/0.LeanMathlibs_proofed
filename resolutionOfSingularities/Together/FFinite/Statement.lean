import Mathlib
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace Together.FFinite

open Desingularization

def FFiniteRing (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ _ : CharP R p, (frobenius R p).Finite

def FFiniteNoetherian (X : Scheme.{u}) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime), ∀ U : X.affineOpens, (U.1 : Set X).Nonempty → FFiniteRing Γ(X, U.1) p

def IsRegularLocalRingIffFrobeniusFlat : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    (frobenius R p).Finite → (IsRegularLocalRing R ↔ (frobenius R p).Flat)

def FrobeniusFlatOfIsRegularLocalRing : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    IsRegularLocalRing R → (frobenius R p).Flat

def IsRegularLocalRingOfFrobeniusFlat : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    (frobenius R p).Finite → (frobenius R p).Flat → IsRegularLocalRing R

def FFiniteQuotient : Prop :=
  ∀ (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p], (frobenius A p).Finite →
    ∀ I : Ideal A, I ≠ ⊤ → FFiniteRing (A ⧸ I) p

def FFiniteLocalization : Prop :=
  ∀ (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p], (frobenius A p).Finite →
    ∀ (S : Submonoid A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization S B], Nontrivial B →
      FFiniteRing B p

def FFiniteOfFiniteType : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (p : ℕ) [Fact p.Prime]
    [CharP A p] [CharP B p], (frobenius A p).Finite → (frobenius B p).Finite

def FFiniteResidueField : Prop :=
  ∀ (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p], (frobenius A p).Finite →
    ∀ (P : Ideal A) [P.IsPrime], FFiniteRing P.ResidueField p

def FFiniteFieldExtension : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP K p],
    (frobenius K p).Finite → (⊤ : IntermediateField K L).FG → FFiniteRing L p

def FFiniteAdicCompletion : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    (frobenius R p).Finite →
    ∃ _ : CharP (AdicCompletion (IsLocalRing.maximalIdeal R) R) p,
      (frobenius (AdicCompletion (IsLocalRing.maximalIdeal R) R) p).Finite ∧
      IsPushout (CommRingCat.ofHom (frobenius R p))
        (CommRingCat.ofHom (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)))
        (CommRingCat.ofHom (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)))
        (CommRingCat.ofHom (frobenius (AdicCompletion (IsLocalRing.maximalIdeal R) R) p))

def IsQuasiExcellentRingOfFFinite : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p],
    (frobenius A p).Finite → IsQuasiExcellentRing A

def IsQuasiExcellentOfFFiniteNoetherian : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [IsNoetherian X],
    (∀ U : X.affineOpens, (U.1 : Set X).Nonempty → FFiniteRing Γ(X, U.1) p) →
    IsQuasiExcellent X ∧ ∀ x : X, HasFFiniteResidueFieldAt X x

def ResolutionOfFFinite : Prop :=
  ResolutionTheorem.{u} →
  ∀ (X : Scheme.{u}) [IsNoetherian X], FFiniteNoetherian X → IsReduced X →
    ∃ U : X.Opens, (U : Set X) = (singularLocus X)ᶜ ∧ Dense (U : Set X) ∧
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)

def StrictLogResolutionOfFFinite : Prop :=
  StrictLogResolutionTheorem.{u} →
  ∀ (X : Scheme.{u}) [IsNoetherian X], FFiniteNoetherian X → IsReduced X →
    ∀ B : TopologicalSpace.Closeds X, singularLocus X ⊆ B → interior (B : Set X) = ∅ →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π

def LogResolutionOfPairsOfFFinite : Prop :=
  LogResolutionOfPairsTheorem.{u} →
  ∀ (X : Scheme.{u}) [IsNoetherian X], FFiniteNoetherian X → IsReduced X →
    ∀ Z : TopologicalSpace.Closeds X, interior (Z : Set X) = ∅ →
      ∃ (U : X.Opens) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (U : Set X) = ((Z : Set X) ∪ singularLocus X)ᶜ ∧
        (J.support : Set X) ⊆ (Z : Set X) ∪ singularLocus X ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
        IsIso (π ∣_ U) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)

def PrincipalizationOfFFinite : Prop :=
  PrincipalizationTheorem.{u} →
  ∀ (X : Scheme.{u}) [IsNoetherian X], FFiniteNoetherian X → IsReduced X →
    ∀ I : X.IdealSheafData,
      ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
        (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
        IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
        IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
        IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
            IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩)

def LocalUniformizationOfFFinite : Prop :=
  LocalUniformizationTheorem.{u} →
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], FFiniteNoetherian X →
    ∀ (V : ValuationSubring X.functionField) (x : X), DominatesLocalRingAt V x →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (w : W),
        (J.support : Set X) ⊆ singularLocus X ∧ IsBlowup π J ∧ HasCenterAt V π w ∧ π w = x ∧
          IsRegularLocalRing (W.presheaf.stalk w)

def LogResolutionOverFFiniteRing : Prop :=
  LogResolutionOverQuasiExcellent.{u} →
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    (frobenius R p).Finite → LogResolutionOver R

def ResolutionOverFFiniteRing : Prop :=
  ResolutionTheorem.{u} →
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
    (frobenius R p).Finite → ResolutionOver R

end Together.FFinite
