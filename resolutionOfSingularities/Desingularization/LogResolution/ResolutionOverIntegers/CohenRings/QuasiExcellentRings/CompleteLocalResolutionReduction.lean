import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def IsNormalizationFamily {ι : Type u} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (ν : ∀ i, X i ⟶ Y) : Prop :=
  (∀ i, IsIntegral (X i) ∧ IsNormalScheme (X i) ∧ IsIntegralHom (ν i)) ∧ IsBirational (Sigma.desc ν)

def IsFiniteOverProjective {X : Scheme.{u}} {R : Type u} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (CommRingCat.of R)) (ν : X ⟶ Y), IsProjectiveOver g ∧ IsFinite ν ∧ ν ≫ g = f

def BlowupOfAffineIsProjective : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (X' : Scheme.{u})
    (b : X' ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → IsProjectiveOver b

def IsNoetherianOfProjective : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)),
    IsProjectiveOver f → IsNoetherian X

def ConductorBlowupOfNormalization : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y], IsReduced Y →
    ∀ (ι : Type u) [Finite ι] (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y), (∀ i, IsFinite (ν i)) →
      IsNormalizationFamily ν →
    ∃ cc : Y.IdealSheafData, (cc.support : Set Y) ⊆ nonRegularLocus Y ∧ (∀ i, cc.comap (ν i) ≠ ⊥) ∧
      ∀ (W : ι → Scheme.{u}) (ρ : ∀ i, W i ⟶ X i) (MM : ∀ i, (X i).IdealSheafData),
        (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ i) (MM i)) →
        (∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((cc.comap (ν i)).comap (ρ i))) →
        ∃ K : Y.IdealSheafData,
          (K.support : Set Y) ⊆ (cc.support : Set Y) ∪ ⋃ i, (ν i).base '' ((MM i).support : Set (X i)) ∧
          Desingularization.Blowup.IsBlowupAlongIdealSheaf (Sigma.desc fun i => ρ i ≫ ν i) K

def IsRegularNormalizationStalkOfRegular : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y], IsReduced Y →
    ∀ (ι : Type u) [Finite ι] (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y), (∀ i, IsFinite (ν i)) →
      IsNormalizationFamily ν → ∀ i (y : X i), IsRegularLocalRing (Y.presheaf.stalk ((ν i).base y)) →
        IsRegularLocalRing ((X i).presheaf.stalk y)

def NormalizedBlowupIsBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsIntegral X → IsNormalScheme X →
      IsFiniteOverProjective f → ∀ (W : Scheme.{u}) (ρ : W ⟶ X) (J : X.IdealSheafData), IsNormalizedBlowup ρ J →
        ∃ MM : X.IdealSheafData, MM.support = J.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ MM

def IsProjOverCompSurjective : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] (φ : R →+* A), Function.Surjective φ →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProjectiveOver f →
      IsProjectiveOver (f ≫ Spec.map (CommRingCat.ofHom φ))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
