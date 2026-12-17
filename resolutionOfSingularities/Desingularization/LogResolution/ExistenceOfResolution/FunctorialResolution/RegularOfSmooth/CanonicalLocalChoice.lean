import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.CanonicalLocalChoice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} {R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.LocalChoiceHypotheses (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Prop where
  spans : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SpansAt R
  genericity : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericityAt R
  towerDescent : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescentAt R
  faithful : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfulAt R
  admissibleAscends : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt R
  admissibleDescends : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleDescendsAt R
  locallyCanonical : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonical R

variable (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.LocalChoiceHypotheses R)
include H

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.anchorOfClass (q : Quotient (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R :=
  Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_anchoredIdeal_related H.genericity H.locallyCanonical q.out)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_anchorOfClass (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.anchorOfClass H (Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) o)).toGenericObject := by
  have h1 := Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_anchoredIdeal_related H.genericity H.locallyCanonical (Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) o).out)
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o (Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) o).out :=
    Quotient.exact (s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) (Quotient.out_eq _).symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_trans H.spans h2 h1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R := fun V ξ h ↦
  (Classical.choice (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_anchorSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_anchorOfClass H ⟨V, ξ, h⟩))).ideal

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_eq (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) (A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.anchorOfClass H (Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) o) = A)
    (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H o.variety o.point o.point_isGeneric = s.ideal := by
  subst hA
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_independent H.spans H.towerDescent H.faithful H.admissibleAscends _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_span_ideal_eq {oW oV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R} {A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R} (sW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan oW A) (sV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan oV A) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom oW.variety oV.variety)
    (ha : a.f oW.point = oV.point) : sV.ideal.comap (R.localSchemeMapOfEq a oW.point oV.point ha) = sW.ideal := by
  have hb'' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp sW.toObject a).f sW.point = oV.point := by show a.f (sW.toObject.f sW.point) = oV.point; rw [sW.toObject_apply_point, ha]
  let s'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan oV A := ⟨sW.variety, sW.point, sW.point_isGeneric, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp sW.toObject a, sW.toAnchor, hb'', sW.toAnchor_apply_point⟩
  have he : sV.ideal = s''.ideal := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_independent H.spans H.towerDescent H.faithful H.admissibleAscends _ _
  rw [he]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_injective H.faithful sW.toObject sW.point oW.point sW.toObject_apply_point sW.point_isGeneric oW.point_isGeneric
  rw [← Scheme.IdealSheafData.comap_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R sW.toObject a sW.point oW.point oV.point sW.toObject_apply_point ha,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap H.towerDescent H.admissibleAscends sW]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap H.towerDescent H.admissibleAscends s''

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_canon : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H).IsCanonical := by
  intro V W a w ξ ha hw hξ
  let oW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R := ⟨W, w, hw⟩
  let oV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R := ⟨V, ξ, hξ⟩
  let A := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.anchorOfClass H (Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) oW)
  have hrel : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R oW oV := ⟨W, w, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId W, a, rfl, ha⟩
  have hq : Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) oV = Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) oW :=
    (Quotient.sound (s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid H.spans) hrel).symm
  obtain ⟨sW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_anchorSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_anchorOfClass H oW)
  have hVA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R oV A.toGenericObject := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_anchorOfClass H oV
    rw [hq] at this
    exact this
  obtain ⟨sV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_anchorSpan hVA
  have eV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H V ξ hξ = sV.ideal := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_eq H oV A (by rw [hq]) sV
  have eW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H W w hw = sW.ideal := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_eq H oW A rfl sW
  rw [eV, eW]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_span_ideal_eq H sW sV a ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_ok : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H).IsAdmissible := by
  intro V ξ h
  let o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R := ⟨V, ξ, h⟩
  obtain ⟨s⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_anchorSpan (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_anchorOfClass H o)
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H V ξ h = s.ideal := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_eq H o _ rfl s
  rw [e]
  apply H.admissibleDescends V s.variety s.toObject s.point ξ s.toObject_apply_point s.point_isGeneric h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap H.towerDescent H.admissibleAscends s]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.admissible_pullback_anchor H.admissibleAscends s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_canonical_local_choice : ∃ J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R, J.IsCanonical ∧ J.IsAdmissible :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice H, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_canon H, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localChoice_ok H⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.CanonicalLocalChoice
