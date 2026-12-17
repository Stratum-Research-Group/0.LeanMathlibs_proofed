import Desingularization.FunctorialResolution.CartierPullback.PullbackIdeal
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
namespace Desingularization.FunctorialResolution.SquareRootCharts.PushforwardStability
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.NormalizedBlowupPushforwardStable : Prop :=
  ∀ (X W₁ : Scheme.{u}) [IsNoetherian X] [IsReduced X] (π₁ : W₁ ⟶ X) [IsProper π₁]
    (I : X.IdealSheafData) (J : W₁.IdealSheafData),
    IsNowhereDense (I.support : Set X) →
    (∀ x : X, x ∉ I.support → IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π₁ I →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal π₁ I J d).comap π₁ = (I.comap π₁) ^ d * J

end

end Desingularization.FunctorialResolution.SquareRootCharts.PushforwardStability
