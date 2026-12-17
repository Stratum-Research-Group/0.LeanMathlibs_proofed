import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.NormalForms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.PushoutSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.ι_app_top_comp_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  exact (X.presheaf.map_comp _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
    {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) :
    IsPushout ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop ≫ E.EE.presheaf.map (homOfLE le_top).op) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0).appTop
      (q.app A.1) (t.appTop ≫ Er.EE.presheaf.map (homOfLE le_top).op) := by
  have : IsAffine A.1.toScheme := A.2
  have sq : IsPullback (q ∣_ A.1) ((q ⁻¹ᵁ A.1).ι ≫ t) (A.1.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0) :=
    (isPullback_morphismRestrict q A.1).paste_vert h.1.1
  have P := isPushout_appTop_of_isPullback sq
  refine P.of_iso (Iso.refl _) A.1.topIso (Iso.refl _) (q ⁻¹ᵁ A.1).topIso ?_ ?_ ?_ ?_
  · rw [Scheme.Hom.comp_appTop, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.ι_app_top_comp_topIso_hom, Iso.refl_hom, Category.id_comp]
  · simp
  · rw [morphismRestrict_appTop]
    simp only [Scheme.Opens.topIso_hom, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
    erw [Scheme.Hom.map_appLE]
    exact Scheme.Hom.appLE_map _ _ _
  · rw [Scheme.Hom.comp_appTop, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.ι_app_top_comp_topIso_hom, Iso.refl_hom, Category.id_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.PushoutSections
