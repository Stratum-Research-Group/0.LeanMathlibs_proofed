import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.StructureSheaf
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.exists_generization_isUnit_iff (X : Scheme.{u}) (x : X) (P : Ideal (X.presheaf.stalk x)) [hP : P.IsPrime] :
    ∃ (x' : X) (h : x' ⤳ x), ∀ a : X.presheaf.stalk x,
      IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∉ P := by
  let q : PrimeSpectrum (X.presheaf.stalk x) := ⟨P, hP⟩
  have hgc : (X.fromSpecStalk x) (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
    Scheme.fromSpecStalk_closedPoint
  have hqc : q ⤳ IsLocalRing.closedPoint (X.presheaf.stalk x) :=
    IsLocalRing.specializes_closedPoint q
  have hx' : (X.fromSpecStalk x) q ⤳ x := by
    have hr : (X.fromSpecStalk x) q ∈ Set.range (X.fromSpecStalk x) := ⟨q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact hr
  refine ⟨(X.fromSpecStalk x) q, hx', fun a => ?_⟩
  have hxg : (X.fromSpecStalk x) (IsLocalRing.closedPoint (X.presheaf.stalk x)) ⤳ x :=
    specializes_of_eq hgc
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply (X.fromSpecStalk x) q
    (IsLocalRing.closedPoint (X.presheaf.stalk x)) hqc (X.presheaf.stalkSpecializes hxg a)
  have e1 : X.presheaf.stalkSpecializes ((X.fromSpecStalk x).base.hom.map_specializes hqc)
      (X.presheaf.stalkSpecializes hxg a) = X.presheaf.stalkSpecializes hx' a := by
    rw [← CategoryTheory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have e2 : (X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint (X.presheaf.stalk x))
      (X.presheaf.stalkSpecializes hxg a) =
      StructureSheaf.toStalk (X.presheaf.stalk x) _ a := by
    have h1 := Scheme.stalkClosedPointTo_fromSpecStalk x
    rw [Scheme.stalkClosedPointTo] at h1
    have h2 : (X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint (X.presheaf.stalk x)) =
        (X.presheaf.stalkCongr (by rw [Scheme.fromSpecStalk_closedPoint]; rfl)).hom ≫
          (stalkClosedPointIso (X.presheaf.stalk x)).inv := by
      rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have e3 : ∀ (e : Inseparable
        ((X.fromSpecStalk x) (IsLocalRing.closedPoint (X.presheaf.stalk x))) x),
        (X.presheaf.stalkCongr e).hom (X.presheaf.stalkSpecializes hxg a) = a := by
      intro e
      rw [TopCat.Presheaf.stalkCongr_hom, ← CategoryTheory.comp_apply]
      erw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    rw [h2, stalkClosedPointIso_inv]
    erw [CategoryTheory.comp_apply, e3]
    rfl
  rw [e2] at key
  have : IsLocalHom ((X.fromSpecStalk x).stalkMap q).hom := (X.fromSpecStalk x).prop q
  rw [← e1, ← isUnit_map_iff ((X.fromSpecStalk x).stalkMap q).hom]
  erw [key]
  erw [← CategoryTheory.comp_apply, StructureSheaf.toStalk_stalkSpecializes]
  have hloc := StructureSheaf.IsLocalization.to_stalk (X.presheaf.stalk x) q
  exact IsLocalization.AtPrime.isUnit_to_map_iff
    ((Spec.structureSheaf (X.presheaf.stalk x)).presheaf.stalk q) q.asIdeal a

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.UnitGeneralization
