import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def ExistsProjectiveNormalizationFamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (Y : Scheme.{u}) (f : Y ⟶ Spec (CommRingCat.of A)), IsReduced Y → IsProjectiveOver f →
    ∃ (ι : Type u) (_ : Finite ι) (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y),
      (∀ i, IsFinite (ν i)) ∧ IsNormalizationFamily ν ∧ ∀ i, IsProjectiveOver (ν i ≫ f)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
