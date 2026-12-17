import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution

theorem generic_points_preimage_iff_of_flat : Desingularization.FunctorialResolution.Ingredients.FlatMinimalPointCriterion.{u} := by
  intro X X' f _ S x'
  constructor
  · rintro ⟨hxS, hmin⟩
    refine ⟨⟨hxS, fun y hyS hy => ?_⟩, fun y hfy hy => hmin y (by simpa [Set.mem_preimage, hfy] using hxS) hy⟩
    obtain ⟨y', hy'x', rfl⟩ := Flat.generalizingMap f hy
    rw [hmin y' hyS hy'x']
  · rintro ⟨⟨hxS, hbase⟩, hfib⟩
    refine ⟨hxS, fun y hyS hy => hfib y ?_ hy⟩
    exact hbase (f y) hyS (hy.map f.continuous)

end Desingularization.FunctorialResolution
