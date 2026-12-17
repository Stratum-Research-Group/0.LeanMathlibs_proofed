import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

noncomputable def stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)

def IsStrictNormalCrossingsFamilyAt (X : Scheme.{u}) {q : ℕ} (L : Fin q → TopologicalSpace.Closeds X) (x : X) : Prop :=
  IsRegularLocalRing (X.presheaf.stalk x) ∧
    ∃ (n : ℕ) (r : Fin n → X.presheaf.stalk x) (e : {i : Fin q // x ∈ L i} ↪ Fin n),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk x) n r ∧
        ∀ i : {i : Fin q // x ∈ L i},
          stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i.1)) x = Ideal.span {r (e i)}

def strictTransform {W X : Scheme.{u}} (ν : W ⟶ X) (Z D : Set X) : TopologicalSpace.Closeds W :=
  ⟨closure (ν.base ⁻¹' (D \ Z)), isClosed_closure⟩

def strictTransforms {W X : Scheme.{u}} (ν : W ⟶ X) (Z : Set X) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds X) :
    Fin m → TopologicalSpace.Closeds W :=
  fun i => strictTransform ν Z (D i)

def IsNormalCrossingsWithStrictTransforms {W X : Scheme.{u}} (ν : W ⟶ X) (Z : Set X) {m : ℕ} (D : Fin m → TopologicalSpace.Closeds X) : Prop :=
  ∃ (q : ℕ) (V : Fin q → TopologicalSpace.Closeds W), (∀ j, IsIrreducible (V j : Set W)) ∧
    (⋃ j, (V j : Set W)) = ν.base ⁻¹' Z ∧ ∀ w : W, IsStrictNormalCrossingsFamilyAt W (Fin.append V (strictTransforms ν Z D)) w

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
