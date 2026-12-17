import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.FiniteFrobeniusLogResolution
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.AdicCompletionResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

def IsLocallyIrreducibleAt (Y : Scheme.{u}) (Z C : Set Y) (w : Y) : Prop :=
  ∀ η₁ η₂ : Y, η₁ ∈ C \ Z → η₂ ∈ C \ Z → η₁ ⤳ w → η₂ ⤳ w → ∃ η ∈ C \ Z, η ⤳ η₁ ∧ η ⤳ η₂

def ExistsBlowupIsLocallyIrreducibleAt : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y] (Z : Set Y), IsClosed Z → ∀ (c : ℕ) (C : Fin c → TopologicalSpace.Closeds Y),
    (∀ j, ∀ y, y ∉ Z → IsLocallyIrreducibleAt Y Z (C j) y) →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ Y), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set Y) ⊆ Z ∧
      (∀ y, (∀ j, IsLocallyIrreducibleAt Y Z (C j) y) → y ∉ a.support) ∧ ∀ j w, IsLocallyIrreducibleAt W (ρ.base ⁻¹' Z) (ρ.base ⁻¹' (C j : Set Y)) w

def IsLocallyIrreducibleAtOfBlowup : Prop :=
  ∀ (Y W : Scheme.{u}) (ρ : W ⟶ Y) (a : Y.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a → ∀ Z C : Set Y, (a.support : Set Y) ⊆ Z →
    ∀ w : W, IsLocallyIrreducibleAt Y Z C (ρ.base w) → IsLocallyIrreducibleAt W (ρ.base ⁻¹' Z) (ρ.base ⁻¹' C) w

def IsLocallyIrreducibleAtOfIsSncAt : Prop :=
  ∀ (Y : Scheme.{u}) (E : Y.IdealSheafData) (ι : Type) (dd : ι → Y.IdealSheafData) (y : Y), IsSncAt E dd y →
    ∀ j, IsLocallyIrreducibleAt Y (E.support : Set Y) ((dd j).support : Set Y) y

def IsSncAtIffIsSimpleNormalCrossingsAt : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y] (E : Y.IdealSheafData) (ι : Type) [Finite ι] (dd : ι → Y.IdealSheafData) (y : Y),
    (stalkIdeal E y).IsPrincipal → (∀ j, (stalkIdeal (dd j) y).IsPrincipal) →
    (∀ t : Y, t ⤳ y → t ∉ E.support → IsSncAt E dd t) → (∀ j, IsLocallyIrreducibleAt Y (E.support : Set Y) ((dd j).support : Set Y) y) →
    (IsSncAt E dd y ↔ IsSimpleNormalCrossingsAt Y ((E.support : Set Y) ∪ ⋃ j, ((dd j).support : Set Y)) y)

def ExistsLogResolutionOfRegularIntegral : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ Bd Z : Set X, IsClosed Bd → IsClosed Z → Z ⊆ Bd → Bd ≠ Set.univ → (∀ x, x ∉ Z → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ Z ∧
      (∀ x, IsSimpleNormalCrossingsAt X Bd x → IsInvertibleAt a x) ∧ ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w

def ExistsLogResolutionOfRegular : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ Bd Z : Set X, IsClosed Bd → IsClosed Z → Z ⊆ Bd → interior Bd = ∅ → (∀ x, x ∉ Z → IsSimpleNormalCrossingsAt X Bd x) →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (ρ : W ⟶ X), Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a ∧ (a.support : Set X) ⊆ Z ∧
      (∀ x, IsSimpleNormalCrossingsAt X Bd x → IsInvertibleAt a x) ∧ ∀ w : W, IsSimpleNormalCrossingsAt W (ρ.base ⁻¹' Bd) w

def HasLogResolutionOverFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (E : Y.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → ∀ (ι : Type) [Finite ι] (dd : ι → Y.IdealSheafData),
    (∀ j y, (stalkIdeal (dd j) y).IsPrincipal) → (∀ y, y ∉ E.support → IsSncAt E dd y) → HasLogResolution Y E dd

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
