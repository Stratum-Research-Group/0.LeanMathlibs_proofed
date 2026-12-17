import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftExistenceAndLogDescent.FunctorialResolutionOverInt

universe u

namespace Desingularization.FunctorialOverIntegers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits in
theorem functorialResolutionOverIntegers :
  ∃ T : ∀ V : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X,
    (∀ V : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, ∃ R : V.X.Opens, (∀ x : V.X, x ∈ R ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) ∧
      ∀ i : ℕ,
        ((((T V).c i).support : Set ((T V).Y i)) ⊆ (T V).p i ⁻¹' Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X) ∧
        IsNowhereDense (((T V).c i).support : Set ((T V).Y i)) ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) → (T V).c i = ⊤) ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) →
          ∀ y : (T V).Y i, IsRegularLocalRing (((T V).Y i).presheaf.stalk y)) ∧
        IsProper ((T V).p i) ∧ IsReduced ((T V).Y i) ∧
        Dense (((T V).p i ⁻¹ᵁ R : ((T V).Y i).Opens) : Set ((T V).Y i)) ∧
        IsIso ((T V).p i ∣_ R)) ∧
    ∀ (V V' : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (f : V'.X ⟶ V.X), Smooth f →
      ∃ g : ∀ i, (T V').Y i ⟶ (T V).Y i,
        ∀ i, IsPullback (g i) ((T V').p i) ((T V).p i) f ∧
          (∀ h : (T V').Y i ⟶ (T V).Y i, h ≫ (T V).p i = (T V').p i ≫ f → h = g i) ∧
          (T V').π i ≫ g i = g (i + 1) ≫ (T V).π i ∧
          (T V').c i = ((T V).c i).comap (g i) :=
  Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftExistenceAndLogDescent.functorial_resolution_over_int.{u}

end Desingularization.FunctorialOverIntegers
