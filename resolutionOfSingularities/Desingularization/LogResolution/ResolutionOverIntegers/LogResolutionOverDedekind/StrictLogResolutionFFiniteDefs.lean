import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StrictLogResolutionDefs
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def StrictLogResolutionOfFFiniteBoundary : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → IsReduced X →
    ∀ B : TopologicalSpace.Closeds X, CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), ∀ (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], IsFrobeniusFinite p (X.residueField x)) →
      HasStrictLogResolutionByBlowup X B

def StrictLogResolutionOfPosCharFFiniteBoundary : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → IsReduced X →
    ∀ B : TopologicalSpace.Closeds X, CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), ringChar (X.residueField x) ≠ 0) →
      (∀ x ∈ (B : Set X), ∀ (p : ℕ) [Fact p.Prime] [CharP (X.residueField x) p], IsFrobeniusFinite p (X.residueField x)) →
      HasStrictLogResolutionByBlowup X B

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
