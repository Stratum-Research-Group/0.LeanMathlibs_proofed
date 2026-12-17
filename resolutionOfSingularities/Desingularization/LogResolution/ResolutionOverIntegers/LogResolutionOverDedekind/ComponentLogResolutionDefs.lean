import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalLogResolutionWithDivisorsDefs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def ComponentLogResolution (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsIntegral X → IsNormalScheme X → IsProjectiveOver f →
    interior (closedFiber f) = ∅ → (∀ x : X, x ∉ closedFiber f → IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ closedFiber f) = D i) →
      (∀ x : X, x ∉ closedFiber f → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (l : ℕ) (I : Fin l → X.IdealSheafData), (∀ i, ((I i).support : Set X) ⊆ closedFiber f) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ closedFiber f ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsNormalCrossingsWithStrictTransforms ν (closedFiber f) D ∧
          ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap ν)

def ComponentLogResolutionCompleteLocal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) → ComponentLogResolution.{u} A

def ComponentLogResolutionEqualChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) → (p : A) = 0 →
      ComponentLogResolution.{u} A

def ComponentLogResolutionMixedChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsIntegral X → IsNormalScheme X → IsProjectiveOver f →
    ((p : Γ(X, ⊤)) ≠ 0) →
    interior (closedFiber f) = ∅ → (∀ x : X, x ∉ closedFiber f → IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ closedFiber f) = D i) →
      (∀ x : X, x ∉ closedFiber f → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (l : ℕ) (I : Fin l → X.IdealSheafData), (∀ i, ((I i).support : Set X) ⊆ closedFiber f) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ closedFiber f ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsNormalCrossingsWithStrictTransforms ν (closedFiber f) D ∧
          ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap ν)

def ComponentLogResolutionOfEqualAndMixedChar : Prop := ComponentLogResolutionEqualChar.{u} → ComponentLogResolutionMixedChar.{u} → ComponentLogResolutionCompleteLocal.{u}

def LocalLogResolutionOfComponentLogResolution : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
      ComponentLogResolution.{u} A → LocalLogResolutionWithDivisors.{u} A

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
