import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

abbrev LocalCompletion (A : Type u) [CommRing A] [IsLocalRing A] : Type u := AdicCompletion (maximalIdeal A) A

def LocalResolutionProperty (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (S' : Scheme.{u}) (b : S' ⟶ Spec (CommRingCat.of A)) (J : (Spec (CommRingCat.of A)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → IsReduced S' → IsClosed (nonRegularLocus S') →
      nonRegularLocus S' ⊆ b.base ⁻¹' {closedPoint A} → ResolvesByBlowup S'

def ResolvesByBlowupOfLocalResolution : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsLocallyQuasiExcellent X → IsReduced X →
    ∀ (J₀ : X.IdealSheafData) (X₁ : Scheme.{u}) (π₀ : X₁ ⟶ X), (J₀.support : Set X) ⊆ nonRegularLocus X →
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π₀ J₀ →
      (∀ x : X, x ∈ π₀.base '' nonRegularLocus X₁ → LocalResolutionProperty (X.presheaf.stalk x)) → ResolvesByBlowup X

def LocalResolutionPropertyOfCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsRegularAlgebra A (LocalCompletion A) → LocalResolutionProperty (LocalCompletion A) → LocalResolutionProperty A

def StalkToCompletionIsRegular : Prop :=
  ∀ (X : Scheme.{u}), IsLocallyQuasiExcellent X → ∀ x : X,
    IsRegularAlgebra (X.presheaf.stalk x) (LocalCompletion (X.presheaf.stalk x))

def CompletionIsNoetherianComplete : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsNoetherianRing (LocalCompletion A) ∧ IsAdicComplete (maximalIdeal (LocalCompletion A)) (LocalCompletion A) ∧
      Nonempty (ResidueField (LocalCompletion A) ≃+* ResidueField A)

def IsClosedSingularLocusOfFiniteType : Prop :=
  ∀ (X Y : Scheme.{u}) [IsNoetherian X] (f : Y ⟶ X) [LocallyOfFiniteType f], IsLocallyQuasiExcellent X →
    IsClosed (nonRegularLocus Y)

def BlowupCompIsBlowup : Prop :=
  ∀ (X X₁ X₂ : Scheme.{u}) [IsNoetherian X] (π₁ : X₁ ⟶ X) (π₂ : X₂ ⟶ X₁) (J₁ : X.IdealSheafData)
    (J₂ : X₁.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf π₁ J₁ → Desingularization.Blowup.IsBlowupAlongIdealSheaf π₂ J₂ →
    ∃ K : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf (π₂ ≫ π₁) K ∧
      (K.support : Set X) ⊆ (J₁.support : Set X) ∪ π₁.base '' (J₂.support : Set X₁)

def CohenStructureTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∃ (m : ℕ) (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O),
      IsCohenRing p (ResidueField A) O ∧ ∃ φ : MvPowerSeries (Fin m) O →+* A, Function.Surjective φ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
