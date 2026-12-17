import Desingularization.FunctorialResolution.LocalChoice.ReductionToLocalConditions
import Desingularization.FunctorialResolution.Ingredients.LocalCentersAndGlobalCenters
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

namespace LocalChoice

variable {k : Type u} [Field k] {j : ℕ} {R : FunctorialBlowupTower k j}

structure GluingHypotheses (R : FunctorialBlowupTower k j) : Prop where
  common_roof_exists : CommonRoofExists R
  generic_of_admissible : GenericOfAdmissible R
  tower_ideal_descent : TowerIdealDescent R
  map_comap : MapComapIdentity R
  admissible_ascends : AdmissibleAscends R
  admissible_descends : AdmissibleDescends R
  local_canonical : HasInvariantLocalCenters R

variable (H : GluingHypotheses R)
include H

noncomputable def chosenAnchor (q : Quotient (relatedSetoid H.common_roof_exists)) : Anchor R :=
  Classical.choose (exists_anchor_related H.generic_of_admissible H.local_canonical q.out)

lemma related_chosenAnchor (o : MarkedPoint R) : Related R o (chosenAnchor H (Quotient.mk (relatedSetoid H.common_roof_exists) o)).toMarkedPoint := by
  have hout : Related R (Quotient.mk (relatedSetoid H.common_roof_exists) o).out o :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (relatedSetoid H.common_roof_exists) o))
  exact related_trans H.common_roof_exists (related_symm hout)
    (Classical.choose_spec (exists_anchor_related H.generic_of_admissible H.local_canonical
      (Quotient.mk (relatedSetoid H.common_roof_exists) o).out))

noncomputable def gluedChoice : LocalCenterChoice R := fun V ξ h ↦
  (Classical.choice (nonempty_smoothRoof (related_chosenAnchor H ⟨V, ξ, h⟩))).descendedIdeal

lemma gluedChoice_eq_descendedIdeal (o : MarkedPoint R) (A : Anchor R) (hA : chosenAnchor H (Quotient.mk (relatedSetoid H.common_roof_exists) o) = A)
    (s : SmoothRoof o A) : gluedChoice H o.variety o.point o.isGeneric = s.descendedIdeal := by
  subst hA
  show (Classical.choice (nonempty_smoothRoof (related_chosenAnchor H o))).descendedIdeal = s.descendedIdeal
  exact descendedIdeal_independent H.common_roof_exists H.tower_ideal_descent H.map_comap H.admissible_ascends _ s

lemma descendedIdeal_comap_eq {oW oV : MarkedPoint R} {A : Anchor R} (sW : SmoothRoof oW A) (sV : SmoothRoof oV A) (a : SmoothMorphism oW.variety oV.variety)
    (ha : a.f oW.point = oV.point) : sV.descendedIdeal.comap (R.localSchemeMapOfEq a oW.point oV.point ha) = sW.descendedIdeal := by
  have hwV : (sW.toPoint.comp a).f sW.apexPoint = oV.point := by
    show a.f (sW.toPoint.f sW.apexPoint) = oV.point
    rw [sW.map_apexPoint_point, ha]
  have key : (sV.descendedIdeal.comap (R.localSchemeMapOfEq a oW.point oV.point ha)).comap
      (R.localSchemeMapOfEq sW.toPoint sW.apexPoint oW.point sW.map_apexPoint_point) =
      A.ideal.comap (R.localSchemeMapOfEq sW.toAnchor sW.apexPoint A.point sW.map_apexPoint_anchor) := by
    rw [← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp sW.toPoint a sW.apexPoint oW.point oV.point sW.map_apexPoint_point ha]
    obtain ⟨Y, c, d, y, hy, hc, hd, hcd⟩ := H.common_roof_exists _ _ _ (sW.toPoint.comp a) sV.toPoint
      sW.apexPoint sV.apexPoint sW.apexPoint_isGeneric sV.apexPoint_isGeneric
      (by rw [hwV, sV.map_apexPoint_point])
    apply comap_injective_of_map_comap H.map_comap c y sW.apexPoint hc hy sW.apexPoint_isGeneric
    have hdV : (d.comp sV.toPoint).f y = oV.point := by
      show sV.toPoint.f (d.f y) = oV.point
      rw [hd, sV.map_apexPoint_point]
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp c (sW.toPoint.comp a) y sW.apexPoint oV.point hc hwV,
      ← R.localMapAt_comp c sW.toAnchor y sW.apexPoint A.point hc sW.map_apexPoint_anchor,
      R.localMapAt_congr (c.comp (sW.toPoint.comp a)) (d.comp sV.toPoint) hcd y oV.point _ hdV,
      R.localMapAt_comp d sV.toPoint y sV.apexPoint oV.point hd sV.map_apexPoint_point,
      Scheme.IdealSheafData.comap_comp,
      descendedIdeal_comap H.tower_ideal_descent H.admissible_ascends sV,
      ← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp d sV.toAnchor y sV.apexPoint A.point hd sV.map_apexPoint_anchor]
    exact A.invariant Y y hy _ _ _ _
  exact comap_injective_of_map_comap H.map_comap sW.toPoint sW.apexPoint oW.point sW.map_apexPoint_point
    sW.apexPoint_isGeneric oW.isGeneric _ _
    (key.trans (descendedIdeal_comap H.tower_ideal_descent H.admissible_ascends sW).symm)

theorem gluedChoice_canonical : (gluedChoice H).IsCanonical := by
  intro V W a w ξ ha hw hξ
  let oW : MarkedPoint R := ⟨W, w, hw⟩
  let oV : MarkedPoint R := ⟨V, ξ, hξ⟩
  have hrel : Related R oW oV := ⟨W, w, hw, SmoothMorphism.id W, a, rfl, ha⟩
  have hq : Quotient.mk (relatedSetoid H.common_roof_exists) oW =
      Quotient.mk (relatedSetoid H.common_roof_exists) oV := Quotient.sound hrel
  have hAW : chosenAnchor H (Quotient.mk (relatedSetoid H.common_roof_exists) oW) =
      chosenAnchor H (Quotient.mk (relatedSetoid H.common_roof_exists) oV) := by rw [hq]
  obtain ⟨sV⟩ := nonempty_smoothRoof (related_chosenAnchor H oV)
  obtain ⟨sW⟩ := nonempty_smoothRoof (hAW ▸ related_chosenAnchor H oW)
  have e1 : gluedChoice H V ξ hξ = sV.descendedIdeal := gluedChoice_eq_descendedIdeal H oV _ rfl sV
  have e2 : gluedChoice H W w hw = sW.descendedIdeal := gluedChoice_eq_descendedIdeal H oW _ hAW sW
  rw [e1, e2]
  exact descendedIdeal_comap_eq H sW sV a ha

theorem gluedChoice_admissible : (gluedChoice H).IsAdmissible := by
  intro V ξ h
  let o : MarkedPoint R := ⟨V, ξ, h⟩
  obtain ⟨s⟩ := nonempty_smoothRoof (related_chosenAnchor H o)
  have e : gluedChoice H V ξ h = s.descendedIdeal := gluedChoice_eq_descendedIdeal H o _ rfl s
  rw [e]
  apply H.admissible_descends o.variety s.apex s.toPoint s.apexPoint o.point s.map_apexPoint_point
    s.apexPoint_isGeneric o.isGeneric
  rw [descendedIdeal_comap H.tower_ideal_descent H.admissible_ascends s]
  exact roof_admissible H.admissible_ascends s

end LocalChoice

namespace Ingredients

theorem local_choice_of_ingredients (hSpan : ExistsSmoothSpanOfGenericPoints.{u}) (hGen : GenericOfAdmissible.{u}) (hDesc : TowerIdealDescent.{u})
    (hFF : MapComapIdentity.{u}) (hUp : AdmissibleAscends.{u}) (hDown : AdmissibleDescends.{u}) : ExistsCanonicalLocalCenters.{u} := by
  intro k _ _ p _ _ j R hLoc
  let H : LocalChoice.GluingHypotheses R :=
    { common_roof_exists := hSpan k p j R
      generic_of_admissible := hGen k p j R
      tower_ideal_descent := hDesc k p j R
      map_comap := hFF k p j R
      admissible_ascends := hUp k p j R
      admissible_descends := hDown k p j R
      local_canonical := hLoc }
  exact ⟨LocalChoice.gluedChoice H, LocalChoice.gluedChoice_canonical H, LocalChoice.gluedChoice_admissible H⟩

end Ingredients

end Desingularization.FunctorialResolution
