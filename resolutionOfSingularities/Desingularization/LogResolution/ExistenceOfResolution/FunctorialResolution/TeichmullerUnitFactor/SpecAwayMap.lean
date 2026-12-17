import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.SpecAwayMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.specAwayMap {R : Type u} [CommRing R] (t : R) :
    Spec (CommRingCat.of (Localization.Away t)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t)))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.flat_specAwayMap {R : Type u} [CommRing R] (t : R) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.specAwayMap t) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.specAwayMap, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TeichmullerUnitFactor.SpecAwayMap
