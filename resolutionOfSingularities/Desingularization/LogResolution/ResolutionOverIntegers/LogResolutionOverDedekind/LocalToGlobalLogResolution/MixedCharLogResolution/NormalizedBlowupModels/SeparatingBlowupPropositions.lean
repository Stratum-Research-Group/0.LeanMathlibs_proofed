import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.CompleteLocalLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def ExistsSeparatingLogSncBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType f] [QuasiCompact f], IsIntegral X →
    ((p : Γ(X, ⊤)) = 0) →
    ∀ (P : X.IdealSheafData), P ≠ ⊥ → (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap f ≤ P →
    ∀ (m : ℕ) (D : Fin m → Closeds X), (∀ i, closure ((D i : Set X) \ (P.support : Set X)) = D i) →
      (∀ x : X, x ∉ P.support → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (l : ℕ) (I : Fin l → X.IdealSheafData), (∀ i, I i ≠ ⊥) → (∀ i, ((I i).support : Set X) ⊆ P.support) →
    ∀ (U : X.Opens), (∀ x ∈ U, IsLocallySncUnionAt X (P.support : Set X) D x) →
      (∀ x ∈ U, (stalkIdeal P x).IsPrincipal ∧ ∀ i, (stalkIdeal (I i) x).IsPrincipal) →
    ∀ (s : ℕ) (pr : Fin s → Fin m × Fin m), (∀ j, (D (pr j).1 : Set X) ∩ D (pr j).2 ⊆ (P.support : Set X) \ U) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X), J ≠ ⊥ ∧ IsIntegral W ∧
        (J.support : Set X) ⊆ P.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsIso (ν ∣_ U) ∧
        IsNormalCrossingsWithStrictTransforms ν (P.support : Set X) D ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P.comap ν) ∧
        (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap ν)) ∧
        ∀ j, (strictTransforms ν (P.support : Set X) D (pr j).1 : Set W) ∩ strictTransforms ν (P.support : Set X) D (pr j).2 = ∅

def ExistsBlowupIsEffectiveCartier : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (Q : X.IdealSheafData), Q ≠ ⊥ →
    ∃ (W : Scheme.{u}) (b : W ⟶ X), IsIntegral W ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf b Q ∧ LocallyOfFiniteType b ∧ QuasiCompact b ∧
      IsSeparated b ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Q.comap b) ∧
      ∀ U : X.Opens, (∀ x ∈ U, (stalkIdeal Q x).IsPrincipal) → IsIso (b ∣_ U)

def IsEffectiveCartierOfMul : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (I J : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I * J) → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I

def IsEffectiveCartierComap : Prop :=
  ∀ (X Y : Scheme.{u}) [IsIntegral X] [IsIntegral Y] (g : Y ⟶ X), g.base (genericPoint Y) = genericPoint X →
    ∀ I : X.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I → Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap g)

def IsStrictNormalCrossingsFamilyAtIffOfIsIsoOver : Prop :=
  ∀ (W X : Scheme.{u}) (b : W ⟶ X) (U₀ : X.Opens), IsIso (b ∣_ U₀) → ∀ (q : ℕ) (L : Fin q → Closeds X) (L' : Fin q → Closeds W),
    (∀ i, (L' i : Set W) ∩ b.base ⁻¹' U₀ = b.base ⁻¹' ((L i : Set X) ∩ U₀)) →
    ∀ w : W, b.base w ∈ U₀ → (IsStrictNormalCrossingsFamilyAt X L (b.base w) ↔ IsStrictNormalCrossingsFamilyAt W L' w)

def StrictTransformCompOfIsIsoOver : Prop :=
  ∀ (X X₁ W : Scheme.{u}) (b : X₁ ⟶ X) (c : W ⟶ X₁) (Z : Closeds X), IsIso (b ∣_ (⟨(Z : Set X)ᶜ, Z.2.isOpen_compl⟩ : X.Opens)) →
    ∀ (m : ℕ) (D : Fin m → Closeds X), strictTransforms c (b.base ⁻¹' (Z : Set X)) (strictTransforms b (Z : Set X) D) = strictTransforms (c ≫ b) (Z : Set X) D

def StrictTransformsDisjointOfBlowup : Prop :=
  ∀ (X W : Scheme.{u}) [IsIntegral X] [IsNoetherian X] (b : W ⟶ X) (Q₀ : X.IdealSheafData) (C C' Z : Closeds X),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b (Q₀ * (Scheme.IdealSheafData.vanishingIdeal C ⊔ Scheme.IdealSheafData.vanishingIdeal C')) →
    (C : Set X) ∩ C' ⊆ Z → (strictTransform b (Z : Set X) (C : Set X) : Set W) ∩ strictTransform b (Z : Set X) (C' : Set X) = ∅

def StrictTransformCompSubsetPreimage : Prop :=
  ∀ (X X₁ W : Scheme.{u}) (b : X₁ ⟶ X) (c : W ⟶ X₁) (Z D : Set X),
    (strictTransform (c ≫ b) Z D : Set W) ⊆ c.base ⁻¹' (strictTransform b Z D : Set X₁)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
