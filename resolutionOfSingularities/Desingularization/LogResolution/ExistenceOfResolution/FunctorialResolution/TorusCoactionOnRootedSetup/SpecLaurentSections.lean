import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.SectionsOverSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.SpecLaurentSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap {X : Scheme.{u}} {L : Type u} [CommRing L] (m : Spec (CommRingCat.of L) ⟶ X) (W : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ m ⁻¹ᵁ W) : Γ(X, W) →+* L :=
  (m.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.appLE_top_eq_app_top {X Y : Scheme.{u}} (m : X ⟶ Y) (e : (⊤ : X.Opens) ≤ m ⁻¹ᵁ ⊤) : m.appLE ⊤ ⊤ e = m.appTop := by
  rw [Scheme.Hom.appLE]
  exact (congrArg (m.app ⊤ ≫ ·) (X.presheaf.map_id _)).trans (Category.comp_id _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap_map_top {X : Scheme.{u}} {L : Type u} [CommRing L] (m : Spec (CommRingCat.of L) ⟶ X) (W : X.Opens)
    (h : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ m ⁻¹ᵁ W) (s : Γ(X, ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap m W h (X.presheaf.map (homOfLE le_top).op s) = (Scheme.ΓSpecIso (CommRingCat.of L)).hom (m.appTop s) := by
  have e1 : X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ≫ m.appLE W ⊤ h = m.appTop := by
    rw [Scheme.Hom.map_appLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.appLE_top_eq_app_top]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap
  rw [← e1]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap_app {X Y : Scheme.{u}} {L : Type u} [CommRing L] (m : Spec (CommRingCat.of L) ⟶ X) (g : X ⟶ Y)
    (U : Y.Opens) (h : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ m ⁻¹ᵁ (g ⁻¹ᵁ U)) (s : Γ(Y, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.ringHomOfSpecMap m (g ⁻¹ᵁ U) h (g.app U s) = (Scheme.ΓSpecIso (CommRingCat.of L)).hom ((m ≫ g).appLE U ⊤ h s) := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.appLE_congr_apply {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f') (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ f' ⁻¹ᵁ U) (s : Γ(Y, U)) : f.appLE U V e s = f'.appLE U V e' s := by
  subst hf; rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme {X : Scheme.{u}} {W : X.Opens} (hA : IsAffineOpen W) :
    Spec (CommRingCat.of (LaurentPolynomial Γ(X, W))) ⟶ X :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : Γ(X, W) →+* LaurentPolynomial Γ(X, W))) ≫ hA.fromSpec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme_appLE {X : Scheme.{u}} {W : X.Opens} (hA : IsAffineOpen W) (e) (x : Γ(X, W)) :
    (Scheme.ΓSpecIso _).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appLE W ⊤ e x) = LaurentPolynomial.C x := by
  have e1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appLE W ⊤ e = (Scheme.ΓSpecIso Γ(X, W)).inv ≫
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : Γ(X, W) →+* LaurentPolynomial Γ(X, W)))).appTop := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme, Scheme.Hom.comp_appLE, hA.fromSpec_app_self, Category.assoc]
    congr 1
  rw [e1, CommRingCat.comp_apply]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv]
  exact (Scheme.ΓSpecIso _).inv_hom_id_apply _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.SpecLaurentSections
