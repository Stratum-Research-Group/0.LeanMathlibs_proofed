import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.StalkUnits
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.stalkToField_stalkSpecializes {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {x' x : S} (h : x' ⤳ x) (a : S.presheaf.stalk x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M x' ((S.presheaf.stalkSpecializes h).hom a) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M x a := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField]
  exact congrArg M.φ (TopCat.Presheaf.stalkSpecializes_comp_apply S.presheaf _ h a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.isUnit_stalkSpecializes_iff_exists_inverse_in_modelPoint (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.UnitsAtModelPoints k := by
  intro K _ _ S _ M x x' h a
  set e := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M x'
  have he : ((e ((S.presheaf.stalkSpecializes h).hom a) : M.point x') : K) =
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom a) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.stalkToField_stalkSpecializes M h a
  rw [← isUnit_map_iff e, ← he]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨((u⁻¹ : (M.point x')ˣ) : M.point x'), (u⁻¹ : (M.point x')ˣ).1.2, ?_⟩
    rw [← hu]
    exact congrArg Subtype.val u.mul_inv
  · rintro ⟨b, hb, hab⟩
    refine IsUnit.of_mul_eq_one (⟨b, hb⟩ : M.point x') (Subtype.ext ?_)
    simpa using hab

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.StalkUnits
