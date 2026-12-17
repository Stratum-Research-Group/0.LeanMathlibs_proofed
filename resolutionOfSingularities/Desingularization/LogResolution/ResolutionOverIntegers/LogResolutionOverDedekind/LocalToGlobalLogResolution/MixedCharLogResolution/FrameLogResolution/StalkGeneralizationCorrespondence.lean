import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

noncomputable def generalizationPrime {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : Ideal (X.presheaf.stalk x) :=
  (IsLocalRing.maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom

def MemClosedIffStalkIdealLePrime : Prop :=
  ∀ (X : Scheme.{u}) (T : Closeds X) (x y : X) (h : y ⤳ x),
    y ∈ T ↔ stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x ≤ generalizationPrime h

def StalkVanishingIdealEqGeneralizationPrime : Prop :=
  ∀ (X : Scheme.{u}) (T : Closeds X) (η x : X), IsGenericPoint η (T : Set X) → ∀ h : η ⤳ x,
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T) x = generalizationPrime h

def StalkVanishingIdealSupEqOfNotMem : Prop :=
  ∀ (X : Scheme.{u}) (T₁ T₂ : Closeds X) (x : X), x ∉ T₂ →
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (T₁ ⊔ T₂)) x =
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal T₁) x

def GeneralizationPrimeSurjective : Prop :=
  ∀ (X : Scheme.{u}) (x : X) (P : Ideal (X.presheaf.stalk x)), P.IsPrime → ∃ (y : X) (h : y ⤳ x), generalizationPrime h = P

def GeneralizationPrimeInjective : Prop :=
  ∀ (X : Scheme.{u}) (x y y' : X) (h : y ⤳ x) (h' : y' ⤳ x), generalizationPrime h = generalizationPrime h' → y = y'

def StalkGeneralizationCorrespondence : Prop := MemClosedIffStalkIdealLePrime.{u} ∧ StalkVanishingIdealEqGeneralizationPrime.{u} ∧ StalkVanishingIdealSupEqOfNotMem.{u} ∧ GeneralizationPrimeSurjective.{u} ∧ GeneralizationPrimeInjective.{u}

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
