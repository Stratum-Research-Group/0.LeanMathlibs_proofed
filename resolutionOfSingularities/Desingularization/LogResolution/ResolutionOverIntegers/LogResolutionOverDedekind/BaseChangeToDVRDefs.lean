import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def NormalCrossingsStrictTransformsOfNormalization : Prop :=
  ∀ (Y : Scheme.{u}) [IsNoetherian Y] (ι : Type u) [Finite ι] (X : ι → Scheme.{u}) (ν : ∀ i, X i ⟶ Y)
    (W : ι → Scheme.{u}) (ρ : ∀ i, W i ⟶ X i) (MM : ∀ i, (X i).IdealSheafData)
    (Z : TopologicalSpace.Closeds Y) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds Y),
    (∀ i, IsFinite (ν i)) → CohenStructureAndGRings.IsNormalizationFamily ν → CohenStructureAndGRings.nonRegularLocus Y ⊆ Z →
    (∀ i, Desingularization.Blowup.IsBlowupAlongIdealSheaf (ρ i) (MM i) ∧ ((MM i).support : Set (X i)) ⊆ (ν i).base ⁻¹' (Z : Set Y)) →
    (∀ i, IsNormalCrossingsWithStrictTransforms (ρ i) ((ν i).base ⁻¹' (Z : Set Y)) (fun j => strictTransform (ν i) (Z : Set Y) (D j : Set Y))) →
    IsNormalCrossingsWithStrictTransforms (Sigma.desc fun i => ρ i ≫ ν i) (Z : Set Y) D

def NormalCrossingsStrictTransformsBlowupInvariant : Prop :=
  ∀ (Y : Scheme.{u}) (K : Y.IdealSheafData) (W₁ W₂ : Scheme.{u}) (c₁ : W₁ ⟶ Y) (c₂ : W₂ ⟶ Y),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf c₁ K → Desingularization.Blowup.IsBlowupAlongIdealSheaf c₂ K →
    ∀ (Z : Set Y) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds Y), IsNormalCrossingsWithStrictTransforms c₁ Z D → IsNormalCrossingsWithStrictTransforms c₂ Z D

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
