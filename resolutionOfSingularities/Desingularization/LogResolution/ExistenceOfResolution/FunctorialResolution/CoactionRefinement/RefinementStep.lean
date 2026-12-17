import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.SmallOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.TwistCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ActionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ExtensionOfInjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.Translations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.RefinementStep
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.mapRingHom_coaction_of_weight {Z : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Z) (U : Z.affineOpens) {S : Type u} [CommRing S]
    (ψ : Γ(Z, U.1) →+* S) (s : Γ(Z, U.1)) (l : ℤ) (hs : s ∈ c.weight U l) :
    (AddMonoidAlgebra.mapRingHom ℤ ψ).comp (c.coaction U) s = AddMonoidAlgebra.single l (ψ s) := by
  rw [RingHom.comp_apply, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff c U l s).mp hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.mapRingHom_single]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fiber_weight_zero {Z Y B : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Z) (U : Z.affineOpens) (U0 : B.affineOpens) (F : Z ⟶ B)
    (hU0 : U.1 ≤ F ⁻¹ᵁ U0.1) (hw0 : ∀ g, F.appLE U0.1 U.1 hU0 g ∈ c.weight U 0)
    (h : Y ⟶ Z) {D : Y.Opens} (hD : IsAffineOpen D) (ψ : Γ(Z, U.1) →+* Γ(Y, D))
    (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ U.2.fromSpec = hD.fromSpec ≫ h) :
    Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapRingHom ℤ ψ).comp (c.coaction U))) ≫ U.2.fromSpec ≫ F =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : Γ(Y, D) →+* _)) ≫ hD.fromSpec ≫ h ≫ F := by
  have hUa : IsAffineOpen U.1 := U.2
  have hU0a : IsAffineOpen U0.1 := U0.2
  rw [← reassoc_of% hψ, ← IsAffineOpen.SpecMap_appLE_fromSpec F hU0a hUa hU0]
  simp only [← Spec.map_comp_assoc]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  change ((AddMonoidAlgebra.mapRingHom ℤ ψ).comp (c.coaction U)) (F.appLE U0.1 U.1 hU0 x) =
    LaurentPolynomial.C (ψ (F.appLE U0.1 U.1 hU0 x))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.mapRingHom_coaction_of_weight c U ψ _ 0 (hw0 x), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.single_zero_eq_C]

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.refinement_step {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}
    (hP : IsPullback q t (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0))
    {Nu Y : Scheme.{u}} (ν : Nu ⟶ Er.I.subscheme) (φ : Y ⟶ Nu) (fY : Y ⟶ Er.EE)
    (hφ : φ ≫ ν ≫ Er.I.subschemeι = fY)
    (cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y)
    (V : Y.affineOpens) (U0' : E.EE.affineOpens) (hV0 : V.1 ≤ fY ⁻¹ᵁ (q ⁻¹ᵁ U0'.1))
    (hV0w : ∀ g : Γ(E.EE, U0'.1), (fY ≫ q).appLE U0'.1 V.1 hV0 g ∈ cY.weight V 0)
    (hV1w : (fY ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cY.weight V 1)
    (hV2w : (fY ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cY.weight V (-(Er.r0 : ℤ)))
    (W : Nu.affineOpens) (U0 : E.EE.affineOpens) (hW0 : W.1 ≤ (ν ≫ Er.I.subschemeι) ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (hW0w : ∀ g : Γ(E.EE, U0.1), (ν ≫ Er.I.subschemeι ≫ q).appLE U0.1 W.1 hW0 g ∈ cN.weight W 0)
    (hW1w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) ∈ cN.weight W 1)
    (hW2w : (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) ∈ cN.weight W (-(Er.r0 : ℤ)))
    (g : Γ(Y, V.1)) (hg : Y.basicOpen g ≤ φ ⁻¹ᵁ W.1) :
    Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap cY V g)) ≫ V.2.fromSpec ≫ fY =
      Spec.map (CommRingCat.ofHom ((AddMonoidAlgebra.mapRingHom ℤ (φ.appLE W.1 (Y.basicOpen g) hg).hom).comp
        (cN.coaction W))) ≫ W.2.fromSpec ≫ ν ≫ Er.I.subschemeι := by
  have hVa : IsAffineOpen V.1 := V.2
  have hWa : IsAffineOpen W.1 := W.2
  have hDg : IsAffineOpen (Y.basicOpen g) := hVa.basicOpen g
  have hψV : Spec.map (CommRingCat.ofHom (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom) ≫ V.2.fromSpec =
      hDg.fromSpec ≫ 𝟙 Y := by
    rw [CommRingCat.ofHom_hom, Category.comp_id]
    exact IsAffineOpen.map_fromSpec hVa hDg (homOfLE (Y.basicOpen_le g)).op
  have hψW : Spec.map (CommRingCat.ofHom (φ.appLE W.1 (Y.basicOpen g) hg).hom) ≫ W.2.fromSpec =
      hDg.fromSpec ≫ φ := by
    rw [CommRingCat.ofHom_hom]
    exact IsAffineOpen.SpecMap_appLE_fromSpec φ hWa hDg hg
  apply hP.hom_ext
  · simp only [Category.assoc]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fiber_weight_zero cY V U0' (fY ≫ q) hV0 hV0w (𝟙 Y) hDg _ hψV,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.fiber_weight_zero cN W U0 (ν ≫ Er.I.subschemeι ≫ q) hW0 hW0w φ hDg _ hψW, reassoc_of% hφ, Category.id_comp]
  · simp only [Category.assoc]
    have hVt : V.1 ≤ (fY ≫ t) ⁻¹ᵁ ⊤ := le_top
    have hWt : W.1 ≤ (ν ≫ Er.I.subschemeι ≫ t) ⁻¹ᵁ ⊤ := le_top
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec (fY ≫ t) (isAffineOpen_top _) hVa hVt,
      ← IsAffineOpen.SpecMap_appLE_fromSpec (ν ≫ Er.I.subschemeι ≫ t) (isAffineOpen_top _) hWa hWt,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv]
    ext1
    have key : ∀ (i : Fin 3) (l : ℤ), (fY ≫ t).appLE ⊤ V.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i) ∈ cY.weight V l →
        (ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i) ∈ cN.weight W l →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap cY V g ((fY ≫ t).appLE ⊤ V.1 hVt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i)) =
          (AddMonoidAlgebra.mapRingHom ℤ (φ.appLE W.1 (Y.basicOpen g) hg).hom).comp (cN.coaction W)
            ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 hWt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i)) := by
      intro i l h1 h2
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.actionMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.mapRingHom_coaction_of_weight cY V _ _ l h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.mapRingHom_coaction_of_weight cN W _ _ l h2]
      congr 1
      have e1 : (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom ((fY ≫ t).appLE ⊤ V.1 hVt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i)) =
          (fY ≫ t).appLE ⊤ (Y.basicOpen g) le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
      have e2 : (φ.appLE W.1 (Y.basicOpen g) hg).hom ((ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ W.1 hWt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i)) =
          (φ ≫ ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ (Y.basicOpen g) le_top (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p i) := by
        rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have e3 : φ ≫ ν ≫ Er.I.subschemeι ≫ t = fY ≫ t := by rw [← hφ]; simp only [Category.assoc]
      have e4 : (φ ≫ ν ≫ Er.I.subschemeι ≫ t).appLE ⊤ (Y.basicOpen g) le_top =
          (fY ≫ t).appLE ⊤ (Y.basicOpen g) le_top := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.appLE_eq_of_eq e3 _ _ _
      exact e1.trans (e2.trans (by rw [e4])).symm
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.twistRing_ext _ _ ?_ ?_
    · exact key 0 1 hV1w hW1w
    · exact key 1 _ hV2w hW2w

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.RefinementStep
