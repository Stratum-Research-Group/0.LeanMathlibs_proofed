import Mathlib
import Desingularization.LogResolution.SimpleNormalCrossings.StrictLogResolution
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius.FiniteFrobenius

open Desingularization.SingleBlowup.BlowupResolutions Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

def LogResolutionOfFiniteFrobenius : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∀ D : Set X, IsClosed D → D ≠ Set.univ →
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U G : X.Opens),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set X) ⊆ D ∪ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (∀ x : X, x ∈ U ↔ x ∉ D ∧ IsRegularLocalRing (X.presheaf.stalk x)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U) ∧
      (∀ x : X, x ∈ G ↔ IsSimpleNormalCrossingsAt X D x) ∧ IsIso (π ∣_ G)

end Desingularization.LogResolution.FFiniteRings.LogResolutionFiniteFrobenius.FiniteFrobenius
