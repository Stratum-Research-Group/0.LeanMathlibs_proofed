import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalizedBlowupLogResolutionDefs
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def IsIrreducibleComponentList {X : Scheme.{u}} (B : Set X) {q : ℕ} (V : Fin q → TopologicalSpace.Closeds X) : Prop :=
  (∀ j, IsIrreducible (V j : Set X)) ∧ (⋃ j, (V j : Set X)) = B ∧ ∀ i j, (V i : Set X) ⊆ V j → i = j

noncomputable def closedFiber {S : Scheme.{u}} {A : Type u} [CommRing A] [IsLocalRing A] (b : S ⟶ Spec (CommRingCat.of A)) : Set S :=
  b.base ⁻¹' {IsLocalRing.closedPoint A}

def LocalLogResolution (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (S : Scheme.{u}) (b : S ⟶ Spec (CommRingCat.of A)) (I : (Spec (CommRingCat.of A)).IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf b I → IsReduced S →
    ∀ (B : TopologicalSpace.Closeds S), CohenStructureAndGRings.nonRegularLocus S ⊆ B → interior (B : Set S) = ∅ → closedFiber b ⊆ B →
      (∃ E : S.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor E ∧ (E.support : Set S) = B) →
    ∀ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds S), IsIrreducibleComponentList (B : Set S) V →
      (∀ x : S, x ∉ closedFiber b → IsStrictNormalCrossingsFamilyAt S V x) →
      ∃ (J : S.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ S),
        (J.support : Set S) ⊆ closedFiber b ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧
          ∃ (r : ℕ) (V' : Fin r → TopologicalSpace.Closeds W), IsIrreducibleComponentList (π.base ⁻¹' (B : Set S)) V' ∧
            ∀ w : W, IsStrictNormalCrossingsFamilyAt W V' w

def LocalLogResolutionOfRationalAlgebra : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra ℚ A], CohenStructureAndGRings.IsQuasiExcellentCommRing A → LocalLogResolution.{u} A

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
