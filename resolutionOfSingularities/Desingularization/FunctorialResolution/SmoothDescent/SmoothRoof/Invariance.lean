import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.AnchorsAndRoofs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.Invariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j}

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set Z) :
    ⇑(f ≫ g) ⁻¹' S = ⇑f ⁻¹' (⇑g ⁻¹' S) := rfl

variable {o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} {A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R}

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.isLocallyPrincipal_anchorIdeal_comap (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) {Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {z : Z.variety.X} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z t.apex) (hc : c.morphism z = t.apexPoint) {W : Scheme.{u}}
    (g : W ⟶ R.localStage Z z) (hgc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (t.apexDatum.center.comap (g ≫ R.localStageMapOfEq c z t.apexPoint hc)))
    (h : (c.comp t.toAnchor).morphism z = A.point) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (A.datum.center.comap (g ≫ R.localStageMapOfEq (c.comp t.toAnchor) z A.point h)) := by
  rw [R.localMapAt_comp c t.toAnchor z t.apexPoint A.point hc t.map_apexPoint_anchor, ← Category.assoc, Scheme.IdealSheafData.comap_comp]
  exact hgc

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.lift_comp_liftToAnchorBlowup (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) {Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {z : Z.variety.X} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z t.apex) (hc : c.morphism z = t.apexPoint)
    {W : Scheme.{u}} (g : W ⟶ R.localStage Z z) (hgc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (t.apexDatum.center.comap (g ≫ R.localStageMapOfEq c z t.apexPoint hc)))
    (h : (c.comp t.toAnchor).morphism z = A.point) :
    t.apexDatum.lift _ hgc ≫ t.liftToAnchorBlowup = A.datum.lift _ (t.isLocallyPrincipal_anchorIdeal_comap c hc g hgc h) := by
  apply A.datum.lift_unique
  rw [Category.assoc, _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.liftToAnchorBlowup, A.datum.lift_proj, ← Category.assoc, t.apexDatum.lift_proj _ hgc, Category.assoc,
    R.localMapAt_comp c t.toAnchor z t.apexPoint A.point hc t.map_apexPoint_anchor]

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.invariantOver_apexDatum (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.FunctorialResolution.SmoothDescent.InvariantOver R t.toPoint t.apexDatum := by
  intro Z z hz c d hc hd _
  have hc' : (c.comp t.toAnchor).morphism z = A.point := by show t.toAnchor.morphism (c.morphism z) = A.point; rw [hc, t.map_apexPoint_anchor]
  have hd' : (d.comp t.toAnchor).morphism z = A.point := by show t.toAnchor.morphism (d.morphism z) = A.point; rw [hd, t.map_apexPoint_anchor]
  refine ⟨?_, ?_⟩
  · show (A.datum.center.comap t.toAnchorLocal).comap _ = (A.datum.center.comap t.toAnchorLocal).comap _
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp c t.toAnchor z t.apexPoint A.point hc t.map_apexPoint_anchor, ← R.localMapAt_comp d t.toAnchor z t.apexPoint A.point hd t.map_apexPoint_anchor]
    exact (A.invariant Z z hz _ _ hc' hd').1
  · intro W g hgc hgd m
    show _ ⁻¹' (t.liftToAnchorBlowup ⁻¹' A.datum.exceptional m) = _ ⁻¹' (t.liftToAnchorBlowup ⁻¹' A.datum.exceptional m)
    rw [← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, ← _root_.Desingularization.FunctorialResolution.SmoothDescent.preimage_comp_apply, t.lift_comp_liftToAnchorBlowup c hc g hgc hc', t.lift_comp_liftToAnchorBlowup d hd g hgd hd']
    exact (A.invariant Z z hz _ _ hc' hd').2 W g (t.isLocallyPrincipal_anchorIdeal_comap c hc g hgc hc') (t.isLocallyPrincipal_anchorIdeal_comap d hd g hgd hd') m

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedIdeal_comap (hDesc : _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt R) (hUp : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R) (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) :
    t.pushedIdeal.comap t.toPointLocal = t.apexIdeal :=
  hDesc o.input t.apex t.toPoint t.apexPoint o.point t.map_apexPoint_point t.apexPoint_isGeneric o.isGeneric t.apexDatum (t.apexDatum_admissible hUp) t.invariantOver_apexDatum

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.comap_injective_of_faithful (hFF : _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt R) {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ)
    (hy : R.IsGenericUnresolvedPoint Y y) (hξ : R.IsGenericUnresolvedPoint X ξ) (J J' : (R.localStage X ξ).IdealSheafData)
    (h : J.comap (R.localStageMapOfEq b y ξ hb) = J'.comap (R.localStageMapOfEq b y ξ hb)) : J = J' := by
  rw [← hFF X Y b y ξ hb hy hξ J, ← hFF X Y b y ξ hb hy hξ J', h]

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedIdeal_independent (hSpan : _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R) (hDesc : _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt R) (hFF : _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt R)
    (hUp : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R) (t t' : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : t.pushedIdeal = t'.pushedIdeal := by
  obtain ⟨Z, e, e', z, hz, hez, he'z, hw⟩ :=
    hSpan t.apex o.input t'.apex t.toPoint t'.toPoint t.apexPoint t'.apexPoint t.apexPoint_isGeneric t'.apexPoint_isGeneric (t.map_apexPoint_point.trans t'.map_apexPoint_point.symm)
  have hzξ : (e.comp t.toPoint).morphism z = o.point := by show t.toPoint.morphism (e.morphism z) = o.point; rw [hez, t.map_apexPoint_point]
  have hzξ' : (e'.comp t'.toPoint).morphism z = o.point := by show t'.toPoint.morphism (e'.morphism z) = o.point; rw [he'z, t'.map_apexPoint_point]
  have hza : (e.comp t.toAnchor).morphism z = A.point := by show t.toAnchor.morphism (e.morphism z) = A.point; rw [hez, t.map_apexPoint_anchor]
  have hza' : (e'.comp t'.toAnchor).morphism z = A.point := by show t'.toAnchor.morphism (e'.morphism z) = A.point; rw [he'z, t'.map_apexPoint_anchor]
  apply _root_.Desingularization.FunctorialResolution.SmoothDescent.comap_injective_of_faithful hFF (e.comp t.toPoint) z o.point hzξ hz o.isGeneric
  have h1 : t.pushedIdeal.comap (R.localStageMapOfEq (e.comp t.toPoint) z o.point hzξ) = t.apexIdeal.comap (R.localStageMapOfEq e z t.apexPoint hez) := by
    rw [R.localMapAt_comp e t.toPoint z t.apexPoint o.point hez t.map_apexPoint_point, Scheme.IdealSheafData.comap_comp, t.pushedIdeal_comap hDesc hUp]
  have h2 : t'.pushedIdeal.comap (R.localStageMapOfEq (e'.comp t'.toPoint) z o.point hzξ') = t'.apexIdeal.comap (R.localStageMapOfEq e' z t'.apexPoint he'z) := by
    rw [R.localMapAt_comp e' t'.toPoint z t'.apexPoint o.point he'z t'.map_apexPoint_point, Scheme.IdealSheafData.comap_comp, t'.pushedIdeal_comap hDesc hUp]
  have hg : R.localStageMapOfEq (e.comp t.toPoint) z o.point hzξ = R.localStageMapOfEq (e'.comp t'.toPoint) z o.point hzξ' :=
    R.localMapAt_congr _ _ (by simp [hw]) z o.point hzξ hzξ'
  rw [h1, hg, h2, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← R.localMapAt_comp e t.toAnchor z t.apexPoint A.point hez t.map_apexPoint_anchor, ← R.localMapAt_comp e' t'.toAnchor z t'.apexPoint A.point he'z t'.map_apexPoint_anchor]
  exact (A.invariant Z z hz _ _ hza hza').1

end

end

end Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.Invariance
