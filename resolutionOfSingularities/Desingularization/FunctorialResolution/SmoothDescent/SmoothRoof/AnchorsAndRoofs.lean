import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.AnchorsAndRoofs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (J : (R.localStage V ξ).IdealSheafData)
    (E : ℕ → Set (_root_.Desingularization.Blowup.blowup J)) : R.LocalBlowupDatum V ξ :=
  ⟨J, _root_.Desingularization.Blowup.blowup J, _root_.Desingularization.Blowup.blowup.proj J, _root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj J, E⟩

structure _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint where
  input : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s
  point : input.variety.X
  isGeneric : R.IsGenericUnresolvedPoint input point

def _root_.Desingularization.FunctorialResolution.SmoothDescent.Related (o₁ o₂ : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) : Prop :=
  ∃ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X) (_ : R.IsGenericUnresolvedPoint Y y) (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y o₁.input) (d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y o₂.input), c.morphism y = o₁.point ∧ d.morphism y = o₂.point

variable {R}

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.related_refl (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o o := ⟨o.input, o.point, o.isGeneric, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id _, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id _, rfl, rfl⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.related_symm {o₁ o₂ : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o₁ o₂ → _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o₂ o₁ := by
  rintro ⟨Y, y, hy, c, d, hc, hd⟩
  exact ⟨Y, y, hy, d, c, hd, hc⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.related_trans (hSpan : _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R) {o₁ o₂ o₃ : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o₁ o₂ → _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o₂ o₃ → _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o₁ o₃ := by
  rintro ⟨Y, y, hy, c₁, d₁, hc₁, hd₁⟩ ⟨Y', y', hy', c₂, d₂, hc₂, hd₂⟩
  obtain ⟨Z, e, e', z, hz, hez, he'z, -⟩ := hSpan Y o₂.input Y' d₁ c₂ y y' hy hy' (hd₁.trans hc₂.symm)
  refine ⟨Z, z, hz, e.comp c₁, e'.comp d₂, ?_, ?_⟩
  · show c₁.morphism (e.morphism z) = o₁.point
    rw [hez, hc₁]
  · show d₂.morphism (e'.morphism z) = o₃.point
    rw [he'z, hd₂]

def _root_.Desingularization.FunctorialResolution.SmoothDescent.relatedSetoid (hSpan : _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R) : Setoid (_root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) :=
  ⟨_root_.Desingularization.FunctorialResolution.SmoothDescent.Related R, ⟨_root_.Desingularization.FunctorialResolution.SmoothDescent.related_refl, _root_.Desingularization.FunctorialResolution.SmoothDescent.related_symm, _root_.Desingularization.FunctorialResolution.SmoothDescent.related_trans hSpan⟩⟩

variable (R)

structure _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor where
  input : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s
  point : input.variety.X
  isGeneric : R.IsGenericUnresolvedPoint input point
  datum : R.LocalBlowupDatum input point
  admissible : R.IsGoodLocalBlowup datum
  invariant : R.IsInvariantLocalBlowup datum

variable {R}

def _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor.toMarkedPoint (A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R) : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R := ⟨A.input, A.point, A.isGeneric⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.exists_anchor_related (hGen : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodPointsGenericAt R) (hLoc : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.HasCanonicalLocalBlowups R) (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) :
    ∃ A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R, _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o A.toMarkedPoint := by
  obtain ⟨W, a, w, haw, D, hok, hinv⟩ := hLoc o.input o.point o.isGeneric
  have hw : R.IsGenericUnresolvedPoint W w := hGen o.input W a w o.point haw o.isGeneric D hok
  exact ⟨⟨W, w, hw, D, hok, hinv⟩, W, w, hw, a, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id W, haw, rfl⟩

structure _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof (o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R) (A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R) where
  apex : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s
  apexPoint : apex.variety.X
  apexPoint_isGeneric : R.IsGenericUnresolvedPoint apex apexPoint
  toPoint : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom apex o.input
  toAnchor : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom apex A.input
  map_apexPoint_point : toPoint.morphism apexPoint = o.point
  map_apexPoint_anchor : toAnchor.morphism apexPoint = A.point

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.nonempty_smoothRoof {o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} {A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R} (h : _root_.Desingularization.FunctorialResolution.SmoothDescent.Related R o A.toMarkedPoint) : Nonempty (_root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) := by
  obtain ⟨Y, y, hy, c, d, hc, hd⟩ := h
  exact ⟨⟨Y, y, hy, c, d, hc, hd⟩⟩

variable {o : _root_.Desingularization.FunctorialResolution.SmoothDescent.MarkedPoint R} {A : _root_.Desingularization.FunctorialResolution.SmoothDescent.Anchor R}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.toPointLocal (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : R.localStage t.apex t.apexPoint ⟶ R.localStage o.input o.point := R.localStageMapOfEq t.toPoint t.apexPoint o.point t.map_apexPoint_point

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.toAnchorLocal (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : R.localStage t.apex t.apexPoint ⟶ R.localStage A.input A.point := R.localStageMapOfEq t.toAnchor t.apexPoint A.point t.map_apexPoint_anchor

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.apexIdeal (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : (R.localStage t.apex t.apexPoint).IdealSheafData := A.datum.center.comap t.toAnchorLocal

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.isLocallyPrincipal_apexIdeal_comap (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (A.datum.center.comap (_root_.Desingularization.Blowup.blowup.proj t.apexIdeal ≫ t.toAnchorLocal)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact (_root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj t.apexIdeal).1

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.liftToAnchorBlowup (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.Blowup.blowup t.apexIdeal ⟶ A.datum.blowupScheme :=
  A.datum.lift (_root_.Desingularization.Blowup.blowup.proj t.apexIdeal ≫ t.toAnchorLocal) t.isLocallyPrincipal_apexIdeal_comap

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.apexDatum (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : R.LocalBlowupDatum t.apex t.apexPoint :=
  _root_.Desingularization.FunctorialResolution.SmoothDescent.datumOfIdeal R t.apexIdeal (fun m => t.liftToAnchorBlowup ⁻¹' A.datum.exceptional m)

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.pushedIdeal (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : (R.localStage o.input o.point).IdealSheafData := t.apexIdeal.map t.toPointLocal

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.compatible_apexDatum_anchor (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R t.toAnchor t.map_apexPoint_anchor A.datum t.apexDatum :=
  ⟨rfl, fun _ _ => rfl⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.apexDatum_admissible (hUp : _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R) (t : _root_.Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof o A) : R.IsGoodLocalBlowup t.apexDatum :=
  hUp A.input t.apex t.toAnchor t.apexPoint A.point t.map_apexPoint_anchor t.apexPoint_isGeneric A.isGeneric A.datum t.apexDatum t.compatible_apexDatum_anchor A.admissible

end

end

end Desingularization.FunctorialResolution.SmoothDescent.SmoothRoof.AnchorsAndRoofs
