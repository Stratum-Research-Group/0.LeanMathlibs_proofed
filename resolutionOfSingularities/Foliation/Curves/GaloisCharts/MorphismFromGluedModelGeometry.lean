import Mathlib
import Foliation.Curves.GaloisCharts.MorphismFromGluedModelStalkMaps

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

section geo

variable {X W : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral W] {φ : W.functionField →+* X.functionField}

theorem genericPoint_mem_of_nonempty_opens (U : W.Opens) [hU : Nonempty U] : genericPoint W ∈ U :=
  ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

theorem partialMap_fromSpecStalkOfMem_genericPoint_eq_comp {Y : Scheme.{u}} (h : W.PartialMap Y) {w : W} (hw : w ∈ h.domain)
    (hg : genericPoint W ∈ h.domain) :
    h.fromSpecStalkOfMem hg =
      Spec.map (W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ w))) ≫
        h.fromSpecStalkOfMem hw := by
  simp only [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc]
  congr 1
  rw [← cancel_mono h.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem fromSpecStalk_comp_dominatedStalk_at_genericPoint {x : X} {w : W} (hd : RingDominates (stalkImage x) (stalkImageVia φ w))
    (θ : X.functionField ⟶ W.functionField) (hθ : ∀ z, φ (θ z) = z) :
    Spec.map (W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ w))) ≫
      Spec.map (dominatedStalkMorphism hd) ≫ X.fromSpecStalk x =
    Spec.map θ ≫ X.fromSpecStalk (genericPoint X) := by
  have e : dominatedStalkMorphism hd ≫
      W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ w)) =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)) ≫ θ := by
    ext a
    apply φ.injective
    change φ (algebraMap (W.presheaf.stalk w) W.functionField (dominatedStalkHom hd a)) =
      φ (θ (algebraMap (X.presheaf.stalk x) X.functionField a))
    rw [dominatedStalkHom_spec, hθ]
  rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

set_option backward.isDefEq.respectTransparency.types false in
theorem specMap_localHom_comp_fromSpecStalk_closedPoint {R : CommRingCat.{u}} [IsLocalRing R] {Y : Scheme.{u}} {y : Y} (ψ : Y.presheaf.stalk y ⟶ R)
    [IsLocalHom ψ.hom] : (Spec.map ψ ≫ Y.fromSpecStalk y) (IsLocalRing.closedPoint R) = y := by
  rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

set_option backward.isDefEq.respectTransparency.types false in
theorem fromSpecStalk_comp_apply_closedPoint {Y Z : Scheme.{u}} (y : Y) (g : Y ⟶ Z) :
    (Y.fromSpecStalk y ≫ g) (IsLocalRing.closedPoint (Y.presheaf.stalk y)) = g y := by
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]

set_option backward.isDefEq.respectTransparency.types false in
theorem germ_comp_stalkClosedPointTo_comp {R : CommRingCat.{u}} [IsLocalRing R] {Y Z : Scheme.{u}} (a : Spec R ⟶ Y) (π : Y ⟶ Z)
    (U : Z.Opens) (hU : (a ≫ π) (IsLocalRing.closedPoint R) ∈ U) :
    Z.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo (a ≫ π) =
      π.app U ≫ Y.presheaf.germ (π ⁻¹ᵁ U) (a (IsLocalRing.closedPoint R)) hU ≫ Scheme.stalkClosedPointTo a := by
  rw [Scheme.stalkClosedPointTo_comp]
  exact Scheme.Hom.germ_stalkMap_assoc π U (a (IsLocalRing.closedPoint R)) hU _

set_option backward.isDefEq.respectTransparency.types false in
theorem germ_comp_stalkClosedPointTo_fromSpecStalk {Y : Scheme.{u}} (y : Y) (V : Y.Opens)
    (hV : (Y.fromSpecStalk y) (IsLocalRing.closedPoint (Y.presheaf.stalk y)) ∈ V) :
    Y.presheaf.germ V _ hV ≫ Scheme.stalkClosedPointTo (Y.fromSpecStalk y) =
      Y.presheaf.germ V y (by rwa [Scheme.fromSpecStalk_closedPoint] at hV) := by
  rw [Scheme.stalkClosedPointTo_fromSpecStalk, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.germ_stalkSpecializes]

instance instNonemptyTopOpensOfIsIntegral (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] : Nonempty (⊤ : Y.Opens) :=
  ⟨⟨genericPoint Y, trivial⟩⟩

theorem specMap_dominatedStalk_comp_structureMorphism {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (pW : W ⟶ Spec (.of k))
    (hk : ∀ s0 : Γ(Spec (.of k), ⊤),
      φ (W.germToFunctionField ⊤ (pW.appTop s0)) = X.germToFunctionField ⊤ (f.appTop s0))
    {x : X} {w : W} (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) :
    (Spec.map (dominatedStalkMorphism hd) ≫ X.fromSpecStalk x) ≫ f = W.fromSpecStalk w ≫ pW := by
  rw [← cancel_mono (Spec (.of k)).toSpecΓ]
  simp only [Category.assoc]
  rw [Scheme.toSpecΓ_naturality, Scheme.fromSpecStalk_toSpecΓ_assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map ?_
  ext s0
  apply eq_of_functionFieldHom_stalk_algebraMap_eq φ w
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, dominatedStalkMorphism_hom]
  rw [dominatedStalkHom_spec]
  erw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]
  rw [hk]

set_option backward.isDefEq.respectTransparency.types false in

theorem eq_of_stalks_dominated_of_isSeparated [X.IsSeparated] {x x' : X} {w : W} (hd : RingDominates (stalkImage x) (stalkImageVia φ w))
    (hd' : RingDominates (stalkImage x') (stalkImageVia φ w))
    (θ : X.functionField ⟶ W.functionField) (hθ : ∀ z, φ (θ z) = z) : x = x' := by
  let sp : W.presheaf.stalk w ⟶ W.functionField :=
    W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ w))
  have : IsDominant (Spec.map sp) := isDominant_of_of_appTop_injective (by
    intro u v huv
    have h1 : ((Spec.map sp).appTop ≫ (Scheme.ΓSpecIso _).hom) u =
        ((Spec.map sp).appTop ≫ (Scheme.ΓSpecIso _).hom) v := by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, huv]
    rw [Scheme.ΓSpecIso_naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
    have h2 := IsFractionRing.injective (W.presheaf.stalk w) W.functionField h1
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1 h2)
  have e : Spec.map (dominatedStalkMorphism hd) ≫ X.fromSpecStalk x =
      Spec.map (dominatedStalkMorphism hd') ≫ X.fromSpecStalk x' :=
    ext_of_isDominant (Spec.map sp) ((fromSpecStalk_comp_dominatedStalk_at_genericPoint hd θ hθ).trans (fromSpecStalk_comp_dominatedStalk_at_genericPoint hd' θ hθ).symm)
  have := congrArg (fun g : Spec (W.presheaf.stalk w) ⟶ X => g (IsLocalRing.closedPoint (W.presheaf.stalk w))) e
  simp only at this
  rwa [specMap_localHom_comp_fromSpecStalk_closedPoint, specMap_localHom_comp_fromSpecStalk_closedPoint] at this

theorem partialMap_hom_of_top_le_domain_fromSpecStalk {Y : Scheme.{u}} (P : W.PartialMap Y) (hle : ⊤ ≤ P.domain) (w : W) :
    W.fromSpecStalk w ≫ W.topIso.inv ≫ W.homOfLE hle ≫ P.hom = P.fromSpecStalkOfMem (hle trivial) := by
  simp only [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc]
  congr 1
  rw [← cancel_mono P.domain.ι, Scheme.Opens.fromSpecStalkOfMem_ι]
  simp only [Category.assoc, Scheme.homOfLE_ι, Scheme.toIso_inv_ι, Category.comp_id]

theorem toRationalMap_toPartialMap_fromSpecStalkOfMem {Y : Scheme.{u}} [Y.IsSeparated] (h : W.PartialMap Y) {w : W} (hw : w ∈ h.domain) :
    h.toRationalMap.toPartialMap.fromSpecStalkOfMem (h.le_domain_toRationalMap hw) =
      h.fromSpecStalkOfMem hw := by
  rw [← Scheme.PartialMap.fromSpecStalkOfMem_restrict h.toRationalMap.toPartialMap h.dense_domain
    h.le_domain_toRationalMap hw]
  simp only [Scheme.PartialMap.fromSpecStalkOfMem]
  rw [Scheme.PartialMap.toPartialMap_toRationalMap_restrict]
  rfl

theorem fromSpecStalkOfMem_eq_of_toRationalMap_eq {Y : Scheme.{u}} [Y.IsSeparated] (g : W ⤏ Y) (h : W.PartialMap Y)
    (hg : h.toRationalMap = g) {w : W} (hw : w ∈ h.domain) (hw' : w ∈ g.toPartialMap.domain) :
    g.toPartialMap.fromSpecStalkOfMem hw' = h.fromSpecStalkOfMem hw := by
  subst hg
  exact toRationalMap_toPartialMap_fromSpecStalkOfMem h hw

set_option backward.isDefEq.respectTransparency.types false in

theorem germ_compatible_of_fromSpecStalk_genericPoint (π : W ⟶ X) {x0 : X} (hd : RingDominates (stalkImage x0) (stalkImageVia φ (genericPoint W)))
    (KI : W.fromSpecStalk (genericPoint W) ≫ π = Spec.map (dominatedStalkMorphism hd) ≫ X.fromSpecStalk x0)
    (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)) :
    φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t := by
  have hgen : genericPoint W ∈ π ⁻¹ᵁ U := genericPoint_mem_of_nonempty_opens _
  have gen' : ∀ (g : Spec (W.presheaf.stalk (genericPoint W)) ⟶ X)
      (hg : g = Spec.map (dominatedStalkMorphism hd) ≫ X.fromSpecStalk x0)
      (hU : g (IsLocalRing.closedPoint _) ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo g =
        X.presheaf.germ U x0 (by subst hg; rwa [specMap_localHom_comp_fromSpecStalk_closedPoint] at hU) ≫
          dominatedStalkMorphism hd := by
    intro g hg hU
    subst hg
    exact Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U hU
  have hpt : (W.fromSpecStalk (genericPoint W) ≫ π) (IsLocalRing.closedPoint _) ∈ U := by
    rw [fromSpecStalk_comp_apply_closedPoint]
    exact hgen
  have key := gen' _ KI hpt
  rw [germ_comp_stalkClosedPointTo_comp, germ_comp_stalkClosedPointTo_fromSpecStalk] at key
  have key2 := congrArg (fun h => h.hom t) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, dominatedStalkMorphism_hom] at key2
  have hid : ∀ b : W.presheaf.stalk (genericPoint W),
      (W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ (genericPoint W)))).hom b = b := by
    intro b
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hspec : ∀ a : X.presheaf.stalk x0,
      φ ((W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes (Set.mem_univ (genericPoint W)))).hom
        (dominatedStalkHom hd a)) = algebraMap (X.presheaf.stalk x0) X.functionField a := dominatedStalkHom_spec hd
  change φ (W.presheaf.germ (π ⁻¹ᵁ U) (genericPoint W) _ (π.app U t)) = _
  rw [key2, ← hid (dominatedStalkHom hd _), hspec]
  erw [Scheme.algebraMap_germ_eq_germToFunctionField]

theorem comp_structureMorphism_eq_of_germ_compatible {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (pW : W ⟶ Spec (.of k))
    (hk : ∀ s0 : Γ(Spec (.of k), ⊤),
      φ (W.germToFunctionField ⊤ (pW.appTop s0)) = X.germToFunctionField ⊤ (f.appTop s0))
    (π : W ⟶ X)
    (hb : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)),
      φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t) :
    π ≫ f = pW := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop]
  ext s0
  apply W.germToFunctionField_injective ⊤
  apply φ.injective
  rw [ConcreteCategory.comp_apply, hk]
  have : Nonempty (π ⁻¹ᵁ ⊤) := ⟨⟨genericPoint W, trivial⟩⟩
  exact hb ⊤ (f.appTop s0)

end geo

end Foliation.Curves.GaloisCharts
