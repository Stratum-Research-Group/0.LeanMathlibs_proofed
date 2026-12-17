import Desingularization.FunctorialResolution.Ingredients.RegularityAlongSmoothMaps
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def ReducedFiberOfSmoothOverLocalScheme : Prop :=
  ∀ (W Y Y' : Scheme.{u}) (c : W ⟶ Y) [Smooth c] (e : W ⟶ Y') (x : Y') (y : Y),
    IsReduced ((pullback.fst e (Y'.fromSpecStalk x) ≫ c).fiber y)

end Desingularization.FunctorialResolution.Ingredients
