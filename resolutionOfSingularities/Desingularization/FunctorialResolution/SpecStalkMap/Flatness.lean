import Desingularization.FunctorialResolution.Ingredients.ReducedFiberOverLocalScheme
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.SpecStalkMap

theorem flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have key : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  infer_instance

end Desingularization.FunctorialResolution.SpecStalkMap
