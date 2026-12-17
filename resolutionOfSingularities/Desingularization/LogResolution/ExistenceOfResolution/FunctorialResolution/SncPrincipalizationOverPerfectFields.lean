import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput {X : Scheme.{u}} {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleBoundaryInput B I ∧ (∀ x : X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B ⊤ x) ∧ (I.support : Set X) ⊆ ⋃ n, B n

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsFunctorialPrincipalizationWithNormalCrossings : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ),
    ∃ T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X,
      (∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
        ∃ G : V.X.Opens, (G : Set V.X) = (⋃ n, B n)ᶜ ∧
          ∀ i : ℕ,
            ((((T V B I).c i).support : Set ((T V B I).Y i)) ⊆ (T V B I).p i ⁻¹' (⋃ n, B n)) ∧
            (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) → (T V B I).c i = ⊤) ∧
            IsProper ((T V B I).p i) ∧ IsReduced ((T V B I).Y i) ∧
            Dense (((T V B I).p i ⁻¹ᵁ G : ((T V B I).Y i).Opens) : Set ((T V B I).Y i)) ∧
            IsIso ((T V B I).p i ∣_ G) ∧
            (∀ n, IsClosed ((T V B I).B i n)) ∧ {n | ((T V B I).B i n).Nonempty}.Finite ∧
            (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) →
              (∀ y : (T V B I).Y i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((T V B I).Y i) ((T V B I).B i) (I.comap ((T V B I).p i)) y) ∧
              (⋃ n, (T V B I).B i n) = (T V B I).p i ⁻¹' (⋃ n, B n))) ∧
      ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
        ∀ (B : Fin s → Set V.X) (I : V.X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I →
        ∃ g : ∀ i, (T V' (fun n => f ⁻¹' B n) (I.comap f)).Y i ⟶ (T V B I).Y i,
          ∀ i, IsPullback (g i) ((T V' (fun n => f ⁻¹' B n) (I.comap f)).p i) ((T V B I).p i) f ∧
            (∀ h : (T V' (fun n => f ⁻¹' B n) (I.comap f)).Y i ⟶ (T V B I).Y i,
              h ≫ (T V B I).p i = (T V' (fun n => f ⁻¹' B n) (I.comap f)).p i ≫ f → h = g i) ∧
            (T V' (fun n => f ⁻¹' B n) (I.comap f)).π i ≫ g i = g (i + 1) ≫ (T V B I).π i ∧
            (T V' (fun n => f ⁻¹' B n) (I.comap f)).c i = ((T V B I).c i).comap (g i) ∧
            ∀ n, (T V' (fun n => f ⁻¹' B n) (I.comap f)).B i n = g i ⁻¹' (T V B I).B i n

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
