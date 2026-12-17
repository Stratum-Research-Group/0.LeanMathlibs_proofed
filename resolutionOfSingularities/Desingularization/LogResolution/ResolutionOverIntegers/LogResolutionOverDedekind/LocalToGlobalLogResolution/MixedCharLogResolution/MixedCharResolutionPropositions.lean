import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

def ExistsLogResolution (p : ℕ) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of Λ)),
    IsIntegral X → IsNormalScheme X → ((p : Γ(X, ⊤)) ≠ 0) → IsQuasiProjectiveOver f →
    ∀ (Z : TopologicalSpace.Closeds X), (∀ x ∈ (Z : Set X), f.base x = IsLocalRing.closedPoint Λ) →
      (∀ x : X, x ∉ Z → IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (Z : Set X)) = D i) →
      (∀ x : X, x ∉ Z → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (l : ℕ) (I : Fin l → X.IdealSheafData), (∀ i, ((I i).support : Set X) ⊆ Z) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ Z ∧ IsNormalizedBlowup ν J ∧ IsNormalCrossingsWithStrictTransforms ν (Z : Set X) D ∧
          ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap ν)

def ExistsLogResolutionDominant (p : ℕ) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of Λ)),
    IsIntegral X → IsNormalScheme X → ((p : Γ(X, ⊤)) ≠ 0) → Function.Injective f.appTop → IsQuasiProjectiveOver f →
    ∀ (Z : TopologicalSpace.Closeds X), (∀ x ∈ (Z : Set X), f.base x = IsLocalRing.closedPoint Λ) →
      (∀ x : X, x ∉ Z → IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (Z : Set X)) = D i) →
      (∀ x : X, x ∉ Z → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (l : ℕ) (I : Fin l → X.IdealSheafData), (∀ i, ((I i).support : Set X) ⊆ Z) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ Z ∧ IsNormalizedBlowup ν J ∧ IsNormalCrossingsWithStrictTransforms ν (Z : Set X) D ∧
          ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap ν)

def ExistsLogResolutionPowerSeries (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (m : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCohenRing p κ O →
    ExistsLogResolution p (MvPowerSeries (Fin m) O)

def ExistsLogResolutionDominantPowerSeries (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (m : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCohenRing p κ O →
    ExistsLogResolutionDominant p (MvPowerSeries (Fin m) O)

def LogResolutionReductionToDominant (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] : Prop :=
  (∀ m, ExistsLogResolutionDominantPowerSeries p κ m) → ∀ m, ExistsLogResolutionPowerSeries p κ m

def ExistsLogResolutionDominantOverBases : Prop := ∀ B : CohenPowerSeriesBase.{u}, ExistsLogResolutionDominant.{u} B.p (PowerSeriesBaseRing B)

def CompleteLogResolutionOfPowerSeries : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], IsFrobeniusFinite p κ → ∀ m, ExistsLogResolutionPowerSeries.{u} p κ m) → ComponentLogResolutionMixedChar.{u}

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
