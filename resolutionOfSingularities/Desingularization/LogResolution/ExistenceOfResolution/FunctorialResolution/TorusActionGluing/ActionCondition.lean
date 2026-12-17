import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionExistsForCoactions : Prop :=
  ∀ (X : Scheme.{u}) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X), c.IsAdmissible → ∃ (W : Scheme.{u}) (pr act : W ⟶ X) (τ : Γ(W, ⊤)ˣ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionCondition
