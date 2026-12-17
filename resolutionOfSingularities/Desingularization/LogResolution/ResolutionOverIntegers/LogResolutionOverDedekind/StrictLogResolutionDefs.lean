import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LogResolutionByBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def HasStrictLogResolutionByBlowup (X : Scheme.{u}) (B : TopologicalSpace.Closeds X) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), (J.support : Set X) ⊆ B ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧
    IsRegularScheme W ∧ Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrictNormalCrossingsDivisor (Desingularization.LogResolution.CharZeroEmbeddedResolution.reducedInverseImage π B) ∧
    (∀ x : X, AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), stalkIdeal J x = Ideal.span {f}) ∧
    ∃ U : X.Opens, (U : Set X) = {x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧ IsIso (π ∣_ U)

def StrictLogResolutionByBlowup : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → IsReduced X → CohenStructureAndGRings.HasFrobeniusFiniteResidueFields X →
    ∀ B : TopologicalSpace.Closeds X, CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ → HasStrictLogResolutionByBlowup X B

def StrictLogResolutionOfPosCharBoundary : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → IsReduced X → CohenStructureAndGRings.HasFrobeniusFiniteResidueFields X →
    ∀ B : TopologicalSpace.Closeds X, CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), ringChar (X.residueField x) ≠ 0) → HasStrictLogResolutionByBlowup X B

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
