import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LogResolutionByBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def LocalLogResolutionWithDivisors (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (S : Scheme.{u}) (b : S ⟶ Spec (CommRingCat.of A)) (I : (Spec (CommRingCat.of A)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b I → IsReduced S → interior (closedFiber b) = ∅ →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds S), (∀ i, closure ((D i : Set S) \ closedFiber b) = D i) →
      (∀ x : S, x ∉ closedFiber b → IsStrictNormalCrossingsFamilyAt S D x) →
      ∃ (J : S.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ S),
        (J.support : Set S) ⊆ closedFiber b ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧ IsNormalCrossingsWithStrictTransforms π (closedFiber b) D

def LocalLogResolutionOfRegularCompletion : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    CohenStructureAndGRings.IsRegularAlgebra A (CohenStructureAndGRings.LocalCompletion A) → LocalLogResolutionWithDivisors.{u} (CohenStructureAndGRings.LocalCompletion A) → LocalLogResolution.{u} A

def LocalLogResolutionOfRegularFormalFibersPosResidueChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    CohenStructureAndGRings.IsRegularAlgebra A (CohenStructureAndGRings.LocalCompletion A) → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) → LocalLogResolution.{u} A

def LocalLogResolutionWithDivisorsOfCompletePosResidueChar : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) → LocalLogResolutionWithDivisors.{u} A

def IsQuasiExcellentRingStalkOfIsQuasiExcellent : Prop :=
  ∀ (X : Scheme.{u}), CohenStructureAndGRings.IsLocallyQuasiExcellent X → ∀ x : X, CohenStructureAndGRings.IsQuasiExcellentCommRing (X.presheaf.stalk x)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
