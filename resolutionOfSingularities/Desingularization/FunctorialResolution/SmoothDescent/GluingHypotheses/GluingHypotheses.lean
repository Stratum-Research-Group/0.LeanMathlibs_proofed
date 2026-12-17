import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.AnchorsAndRoofs
import Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.Invariance
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses.GluingHypotheses
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j}

structure _root_.Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : Prop where
  common_roof_exists : _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R
  generic_of_admissible : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodPointsGenericAt R
  tower_ideal_descent : _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt R
  comap_faithful : _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt R
  blowup_lift_surjective : _root_.Desingularization.FunctorialResolution.SmoothDescent.BlowupMapSurjectiveAt R
  exceptional_descent : _root_.Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDivisorsDescendAt R
  admissible_ascends : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R
  admissible_descends : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodDescendsAt R
  local_canonical : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.HasCanonicalLocalBlowups R

variable (H : _root_.Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses R)
include H

variable {o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} {A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R}

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.isLocallyPrincipal_pushedIdeal_comap (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (t.pushedIdeal.comap (t.apexDatum.proj ≫ t.toPointLocal)) := by
  rw [Scheme.IdealSheafData.comap_comp, t.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends]
  exact t.apexDatum.isBlowup.1

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.liftToPushedBlowup (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : t.apexDatum.blowupScheme ⟶ _root_.Desingularization.Blowup.blowup t.pushedIdeal :=
  (_root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal R t.pushedIdeal (fun _ => ∅)).lift (t.apexDatum.proj ≫ t.toPointLocal) (t.isLocallyPrincipal_pushedIdeal_comap H)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedDatum (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : R.LocalBlowupDatum o.input o.point :=
  _root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal R t.pushedIdeal (fun m => t.liftToPushedBlowup H '' t.apexDatum.exceptional m)

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.compatible_pushedDatum (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R t.toPoint t.map_apexPoint_point (t.pushedDatum H) t.apexDatum :=
  ⟨t.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends, fun hc m =>
    H.exceptional_descent o.input t.apex t.toPoint t.apexPoint o.point t.map_apexPoint_point t.apexPoint_isGeneric o.isGeneric (t.pushedDatum H) t.apexDatum (t.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends) (t.apexDatum_admissible H.admissible_ascends)
      t.invariantOver_apexDatum hc m⟩

omit H in
lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_injective_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : Function.Surjective f) {S T : Set Y}
    (h : ⇑f ⁻¹' S = ⇑f ⁻¹' T) : S = T :=
  Set.preimage_injective.mpr hf h

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.compatible_pushedDatum_of_roof (t t' : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R t'.toPoint t'.map_apexPoint_point (t.pushedDatum H) t'.apexDatum := by
  have hJ : (t.pushedDatum H).center.comap t'.toPointLocal = t'.apexDatum.center := by
    show t.pushedIdeal.comap t'.toPointLocal = t'.apexIdeal
    rw [_root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedIdeal_independent H.common_roof_exists H.tower_ideal_descent H.comap_faithful H.admissible_ascends t t']
    exact t'.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends
  refine ⟨hJ, fun hc m => ?_⟩
  obtain ⟨Z, e, e', z, hz, hez, he'z, hw⟩ :=
    H.common_roof_exists t.apex o.input t'.apex t.toPoint t'.toPoint t.apexPoint t'.apexPoint t.apexPoint_isGeneric t'.apexPoint_isGeneric (t.map_apexPoint_point.trans t'.map_apexPoint_point.symm)
  have hza : (e.comp t.toAnchor).morphism z = A.point := by show t.toAnchor.morphism (e.morphism z) = A.point; rw [hez, t.map_apexPoint_anchor]
  have hza' : (e'.comp t'.toAnchor).morphism z = A.point := by show t'.toAnchor.morphism (e'.morphism z) = A.point; rw [he'z, t'.map_apexPoint_anchor]
  have hg : R.localStageMapOfEq e z t.apexPoint hez ≫ t.toPointLocal = R.localStageMapOfEq e' z t'.apexPoint he'z ≫ t'.toPointLocal := by
    rw [← R.localMapAt_comp e t.toPoint z t.apexPoint o.point hez t.map_apexPoint_point, ← R.localMapAt_comp e' t'.toPoint z t'.apexPoint o.point he'z t'.map_apexPoint_point]
    exact R.localMapAt_congr _ _ (by simp [hw]) z o.point _ _
  have hJZ : t.apexIdeal.comap (R.localStageMapOfEq e z t.apexPoint hez) = t'.apexIdeal.comap (R.localStageMapOfEq e' z t'.apexPoint he'z) := by
    rw [← t.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends, ← t'.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hg, _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedIdeal_independent H.common_roof_exists H.tower_ideal_descent H.comap_faithful H.admissible_ascends t t']
  let DZ : R.LocalBlowupDatum Z z := _root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal R (t'.apexIdeal.comap (R.localStageMapOfEq e' z t'.apexPoint he'z)) (fun _ => ∅)
  have hZ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (t'.apexDatum.center.comap (DZ.proj ≫ R.localStageMapOfEq e' z t'.apexPoint he'z)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact DZ.isBlowup.1
  have hZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (t.apexDatum.center.comap (DZ.proj ≫ R.localStageMapOfEq e z t.apexPoint hez)) := by
    rw [Scheme.IdealSheafData.comap_comp]; show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((t.apexIdeal.comap _).comap DZ.proj)
    rw [hJZ]; exact DZ.isBlowup.1
  let e1 := t'.apexDatum.lift _ hZ'
  let e0 := t.apexDatum.lift _ hZ
  have hsurj : Function.Surjective e1 :=
    H.blowup_lift_surjective t'.apex Z e' z t'.apexPoint he'z hz t'.apexPoint_isGeneric t'.apexDatum DZ rfl hZ'
  apply _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_injective_of_surjective e1 hsurj
  have hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((t.pushedDatum H).center.comap (DZ.proj ≫ R.localStageMapOfEq e z t.apexPoint hez ≫ t.toPointLocal)) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (((t.pushedIdeal.comap t.toPointLocal).comap _).comap DZ.proj)
    rw [t.pushedIdeal_comap H.tower_ideal_descent H.admissible_ascends, ← Scheme.IdealSheafData.comap_comp]; exact hZ
  have h1 : e1 ≫ (t.pushedDatum H).lift (t'.apexDatum.proj ≫ t'.toPointLocal) hc = (t.pushedDatum H).lift _ hX := by
    apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_unique
    rw [Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_proj, ← Category.assoc, t'.apexDatum.lift_proj, Category.assoc, hg]
  have h0 : e0 ≫ t.liftToPushedBlowup H = (t.pushedDatum H).lift _ hX := by
    refine _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_unique (t.pushedDatum H) _ hX (e0 ≫ t.liftToPushedBlowup H) ?_
    show e0 ≫ ((_root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal R t.pushedIdeal (fun _ => ∅)).lift (t.apexDatum.proj ≫ t.toPointLocal) (t.isLocallyPrincipal_pushedIdeal_comap H) ≫ _root_.Desingularization.Blowup.blowup.proj t.pushedIdeal) = _
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_proj, ← Category.assoc, t.apexDatum.lift_proj, Category.assoc]
  rw [← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, h1, ← h0, _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply]
  have hs := (t.compatible_pushedDatum H).2 (t.isLocallyPrincipal_pushedIdeal_comap H) m
  change ⇑e0 ⁻¹' (⇑(t.liftToPushedBlowup H) ⁻¹' (⇑(t.liftToPushedBlowup H) '' t.apexDatum.exceptional m)) = _
  rw [show ⇑(t.liftToPushedBlowup H) ⁻¹' (⇑(t.liftToPushedBlowup H) '' t.apexDatum.exceptional m) = t.apexDatum.exceptional m from hs]
  show e0 ⁻¹' (t.liftToAnchorBlowup ⁻¹' A.datum.exceptional m) = e1 ⁻¹' (t'.liftToAnchorBlowup ⁻¹' A.datum.exceptional m)
  rw [← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, ← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, t.lift_comp_liftToAnchorBlowup e hez DZ.proj hZ hza, t'.lift_comp_liftToAnchorBlowup e' he'z DZ.proj hZ' hza']
  exact (A.invariant Z z hz _ _ hza hza').2 DZ.blowupScheme DZ.proj (t.isLocallyPrincipal_anchorIdeal_comap e hez DZ.proj hZ hza) (t'.isLocallyPrincipal_anchorIdeal_comap e' he'z DZ.proj hZ' hza') m

end

end

end Desingularization.FunctorialResolution.SmoothDescent.GluingHypotheses.GluingHypotheses
