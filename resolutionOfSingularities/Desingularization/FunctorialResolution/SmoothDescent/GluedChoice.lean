import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses.GluingHypotheses
import Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.AnchorsAndRoofs
import Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.Invariance
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.GluedChoice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j}

variable (H : _root_.Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses R)
include H

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.chosenAnchor (q : Quotient (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists)) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R :=
  Classical.choose (_root_.Desingularization.FunctorialResolution.SmoothDescent.exists_anchor_related H.generic_of_admissible H.local_canonical q.out)

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.related_chosenAnchor (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o (_root_.Desingularization.FunctorialResolution.SmoothDescent.chosenAnchor H (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) o)).toMarkedPoint := by
  have hspec := Classical.choose_spec (_root_.Desingularization.FunctorialResolution.SmoothDescent.exists_anchor_related H.generic_of_admissible H.local_canonical (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) o).out)
  have hout : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) o).out :=
    Quotient.exact (s := _root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) (Quotient.out_eq _).symm
  exact _root_.Desingularization.FunctorialResolution.SmoothDescent.related_trans H.common_roof_exists hout hspec

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.chosenSmoothRoof (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o (_root_.Desingularization.FunctorialResolution.SmoothDescent.chosenAnchor H (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) o)) :=
  Classical.choice (_root_.Desingularization.FunctorialResolution.SmoothDescent.nonempty_smoothRoof (_root_.Desingularization.FunctorialResolution.SmoothDescent.related_chosenAnchor H o))

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R := fun V ξ h ↦ (_root_.Desingularization.FunctorialResolution.SmoothDescent.chosenSmoothRoof H ⟨V, ξ, h⟩).pushedDatum H

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_compatible (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) (A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R) (hA : _root_.Desingularization.FunctorialResolution.SmoothDescent.chosenAnchor H (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) o) = A)
    (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R t.toPoint t.map_apexPoint_point (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H o.input o.point o.isGeneric) t.apexDatum := by
  subst hA
  exact _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.compatible_pushedDatum_of_roof H (_root_.Desingularization.FunctorialResolution.SmoothDescent.chosenSmoothRoof H o) t

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_canonical : (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H).IsCanonical := by
  intro V W a w ξ ha hw hξ
  let oW : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R := ⟨W, w, hw⟩
  let oV : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R := ⟨V, ξ, hξ⟩
  let A := _root_.Desingularization.FunctorialResolution.SmoothDescent.chosenAnchor H (Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) oW)
  have hrel : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R oW oV := ⟨W, w, hw, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id W, a, rfl, ha⟩
  have hq : Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) oV = Quotient.mk (_root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) oW :=
    (Quotient.sound (s := _root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid H.common_roof_exists) hrel).symm
  obtain ⟨sW⟩ := _root_.Desingularization.FunctorialResolution.SmoothDescent.nonempty_smoothRoof (_root_.Desingularization.FunctorialResolution.SmoothDescent.related_chosenAnchor H oW)
  have hb'' : (sW.toPoint.comp a).morphism sW.apexPoint = ξ := by show a.morphism (sW.toPoint.morphism sW.apexPoint) = ξ; rw [sW.map_apexPoint_point, ha]
  let t'' : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof oV A := ⟨sW.apex, sW.apexPoint, sW.apexPoint_isGeneric, sW.toPoint.comp a, sW.toAnchor, hb'', sW.map_apexPoint_anchor⟩
  have cV : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R (sW.toPoint.comp a) hb'' (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ) t''.apexDatum :=
    _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_compatible H oV A (by rw [hq]) t''
  have cW : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R sW.toPoint sW.map_apexPoint_point (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H W w hw) sW.apexDatum := _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_compatible H oW A rfl sW
  have hcomp := R.localMapAt_comp sW.toPoint a sW.apexPoint w ξ sW.map_apexPoint_point ha
  refine ⟨?_, fun hc m => ?_⟩
  · apply _root_.Desingularization.FunctorialResolution.SmoothDescent.comap_injective_of_faithful H.comap_faithful sW.toPoint sW.apexPoint w sW.map_apexPoint_point sW.apexPoint_isGeneric hw
    rw [← Scheme.IdealSheafData.comap_comp, ← hcomp, cV.1, cW.1]
  · have hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor
        ((_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H W w hw).center.comap (sW.apexDatum.proj ≫ R.localStageMapOfEq sW.toPoint sW.apexPoint w sW.map_apexPoint_point)) := by
      rw [Scheme.IdealSheafData.comap_comp, cW.1]; exact sW.apexDatum.isBlowup.1
    have hsurj := H.blowup_lift_surjective W sW.apex sW.toPoint sW.apexPoint w sW.map_apexPoint_point sW.apexPoint_isGeneric hw (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H W w hw) sW.apexDatum cW.1 hW
    apply _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_injective_of_surjective _ hsurj
    have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ).center.comap
        (t''.apexDatum.proj ≫ R.localStageMapOfEq (sW.toPoint.comp a) sW.apexPoint ξ hb'')) := by
      rw [Scheme.IdealSheafData.comap_comp, cV.1]; exact t''.apexDatum.isBlowup.1
    have hl : (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H W w hw).lift _ hW ≫ (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ).lift _ hc =
        (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ).lift _ hV := by
      apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_unique
      rw [Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_proj, ← Category.assoc,
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_proj, Category.assoc, hcomp]
    show (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H W w hw).lift _ hW ⁻¹' ((_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ).lift _ hc ⁻¹' (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H V ξ hξ).exceptional m) = _
    rw [← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, hl, cV.2 hV m, cW.2 hW m]
    rfl

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_admissible : (_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H).IsAdmissible := by
  intro V ξ h
  let o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R := ⟨V, ξ, h⟩
  let t := _root_.Desingularization.FunctorialResolution.SmoothDescent.chosenSmoothRoof H o
  exact H.admissible_descends V t.apex t.toPoint t.apexPoint ξ t.map_apexPoint_point t.apexPoint_isGeneric h _ t.apexDatum (_root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.compatible_pushedDatum H t) (t.apexDatum_admissible H.admissible_ascends)

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.localChoiceExists_of_local_properties (hSpan : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GenericSpansExist.{u}) (hGen : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodPointsGeneric.{u}) (hDesc : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerIdealsDescend.{u})
    (hFF : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ComapMapFaithful.{u}) (hSurj : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.BlowupMapSurjective.{u}) (hDE : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ExceptionalDivisorsDescend.{u}) (hUp : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodAscends.{u})
    (hDown : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodDescends.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalChoiceExists.{u} := by
  intro k _ _ p _ _ s j R hLoc
  let H : _root_.Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses R := ⟨hSpan k p s j R, hGen k p s j R, hDesc k p s j R, hFF k p s j R,
    hSurj k p s j R, hDE k p s j R, hUp k p s j R, hDown k p s j R, hLoc⟩
  exact ⟨_root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice H, _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_canonical H, _root_.Desingularization.FunctorialResolution.SmoothDescent.gluedChoice_admissible H⟩

end

end

end Desingularization.FunctorialResolution.SmoothDescent.GluedChoice
