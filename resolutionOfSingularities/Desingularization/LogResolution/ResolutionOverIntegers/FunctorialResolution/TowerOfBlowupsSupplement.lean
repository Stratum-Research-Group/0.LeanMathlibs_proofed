import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p],
    ∃ T : ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X,
      (∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k, ∃ R : V.X.Opens, (∀ x : V.X, x ∈ R ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) ∧
        ∀ i : ℕ,
          ((((T V).c i).support : Set ((T V).Y i)) ⊆ (T V).p i ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X) ∧
          IsNowhereDense (((T V).c i).support : Set ((T V).Y i)) ∧
          (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) → (T V).c i = ⊤) ∧
          (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) →
            ∀ y : (T V).Y i, IsRegularLocalRing (((T V).Y i).presheaf.stalk y)) ∧
          IsProper ((T V).p i) ∧ IsReduced ((T V).Y i) ∧
          Dense (((T V).p i ⁻¹ᵁ R : ((T V).Y i).Opens) : Set ((T V).Y i)) ∧
          IsIso ((T V).p i ∣_ R)) ∧
      ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
        ∃ g : ∀ i, (T V').Y i ⟶ (T V).Y i,
          ∀ i, IsPullback (g i) ((T V').p i) ((T V).p i) f ∧
            (∀ h : (T V').Y i ⟶ (T V).Y i, h ≫ (T V).p i = (T V').p i ≫ f → h = g i) ∧
            (T V').π i ≫ g i = g (i + 1) ≫ (T V).π i ∧
            (T V').c i = ((T V).c i).comap (g i)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HasFunctorialResolutionCharP : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionPerfectField.{u}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf {X : Type u} [TopologicalSpace X] (Z S : Set X) : Prop :=
  Z ⊆ S ∧ IsIrreducible Z ∧ ∀ Z' : Set X, IsIrreducible Z' → Z ⊆ Z' → Z' ⊆ S → Z' = Z

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleBoundaryInput {X : Scheme.{u}} {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) : Prop :=
  (∀ n, IsClosed (B n) ∧ IsNowhereDense (B n)) ∧ {n | (B n).Nonempty}.Finite ∧
    (∀ n m, n ≠ m → ∀ Z : Set X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (B n) → ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (B m)) ∧
    IsNowhereDense ((I.support : Set X))

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
