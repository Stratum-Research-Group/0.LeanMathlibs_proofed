import Mathlib
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution

open Desingularization.SingleBlowup.BlowupResolutions

def ResolutionOverFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

def ReducedResolutionByOneBlowupOverFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set X) ⊆ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)

def ReducedSncResolutionByOneBlowupOverFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (a : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (a.support : Set X) ⊆ Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus X ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      Dense (U : Set X) ∧ IsIso (π ∣_ U) ∧ (∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsSimpleNormalCrossingsComplement W (π ⁻¹ᵁ U)

end Desingularization.LogResolution.FFiniteRings.QuasiExcellentResolution
