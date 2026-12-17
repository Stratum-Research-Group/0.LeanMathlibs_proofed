import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution

lemma isoSpec_inv_app_top (Y : Scheme.{u}) [IsAffine Y] :
    Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
  have h1 : (Y.isoSpec.inv ≫ Y.isoSpec.hom).appTop = 𝟙 _ := by
    rw [Iso.inv_hom_id]; rfl
  rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at h1
  exact (Iso.hom_comp_eq_id _).mp h1

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem affineChart_stalk : Desingularization.FunctorialResolution.Ingredients.ChartStalkLocalization.{u} := by
  intro X Y _ T e _ F φ h Q
  refine ⟨((Spec.stalkIso T Q).symm ≪≫ (asIso (e.stalkMap Q)).symm).commRingCatIsoToRingEquiv,
    fun a => ?_⟩
  have hΓ : F.appTop ≫ e.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ (Spec.map φ).appTop := by
    have h2 := congrArg Scheme.Hom.appTop h
    simp only [Scheme.Hom.comp_appTop] at h2
    rw [h2, isoSpec_inv_app_top]
  have key : φ ≫ CommRingCat.ofHom (algebraMap T (Localization.AtPrime Q.asIdeal)) ≫
      (Spec.stalkIso T Q).inv = F.appTop ≫ X.presheaf.germ ⊤ (e Q) trivial ≫ e.stalkMap Q := by
    rw [Spec.algebraMap_stalkIso_inv, Scheme.Hom.germ_stalkMap]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← reassoc_of% hΓ]
    rfl
  have key2 := congrArg (· ≫ inv (e.stalkMap Q)) key
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at key2
  have key3 := congrArg (fun f => f.hom a) key2
  change (inv (e.stalkMap Q)).hom ((Spec.stalkIso T Q).inv.hom
    (algebraMap T (Localization.AtPrime Q.asIdeal) (φ.hom a))) = _
  exact key3

end Desingularization.FunctorialResolution
