import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.GradingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomOfComp : Prop :=
  ∀ (n : ℕ) (X X' S : Scheme.{u}) (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X') (gS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading S) (e : X' ⟶ X) (a : X ⟶ S),
    gX.IsGradedCover → gX'.IsGradedCover → gS.IsGradedCover → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX a → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gS gX' (e ≫ a) →
    IsReduced X' → (∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0) →
    (∀ (Z : Scheme.{u}) (b1 b2 : Z ⟶ X), IsReduced Z → (∀ z : Z, ((n : ℕ) : Z.presheaf.stalk z) ≠ 0) →
      b1 ≫ a = b2 ≫ a → b1 = b2) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gX' e

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.GradingHomCondition
