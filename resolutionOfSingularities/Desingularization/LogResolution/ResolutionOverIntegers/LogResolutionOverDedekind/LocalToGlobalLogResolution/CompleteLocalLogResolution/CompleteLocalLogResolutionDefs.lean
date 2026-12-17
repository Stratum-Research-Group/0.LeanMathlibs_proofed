import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ComponentLogResolutionDefs
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def IsLocallySncUnionAt (X : Scheme.{u}) (Z : Set X) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds X) (x : X) : Prop :=
  ∃ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds X) (U : X.Opens), x ∈ U ∧ Z ∩ U = (⋃ j, (V j : Set X)) ∩ U ∧
    IsStrictNormalCrossingsFamilyAt X (Fin.append V D) x

def ExistsLogResolutionOverCompleteLocal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsAdicComplete (maximalIdeal A) A → ∀ [CharP (ResidueField A) p], IsFrobeniusFinite p (ResidueField A) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType f] [QuasiCompact f], IsIntegral X →
    ((p : Γ(X, ⊤)) = 0) →
    ∀ (E : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E → (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap f ≤ E →
    ∀ (m : ℕ) (D : Fin m → TopologicalSpace.Closeds X), (∀ i, closure ((D i : Set X) \ (E.support : Set X)) = D i) →
      (∀ x : X, x ∉ E.support → IsStrictNormalCrossingsFamilyAt X D x) →
    ∀ (V : X.Opens), (∀ x ∈ V, IsLocallySncUnionAt X (E.support : Set X) D x) →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X),
        (J.support : Set X) ⊆ E.support ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf ν J ∧ IsIso (ν ∣_ V) ∧ IsNormalCrossingsWithStrictTransforms ν (E.support : Set X) D

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
