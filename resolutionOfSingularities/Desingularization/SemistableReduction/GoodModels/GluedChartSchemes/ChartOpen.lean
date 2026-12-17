import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.GluedGenericPoint

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Opposite
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

abbrev chartOpen (T : Idx D) : (gluedScheme D).Opens := (ιT T) ''ᵁ ⊤

theorem isAffineOpen_chartOpen (T : Idx D) : IsAffineOpen (chartOpen T) :=
  (isAffineOpen_top (Spec (CommRingCat.of (cmp T.1)))).image_of_isOpenImmersion (ιT T)

theorem glueGenericPoint_mem_chartOpen (T : Idx D) : glueGenericPoint D ∈ chartOpen T := by
  rw [glueGenericPoint_eq_openChart_botPoint T]; exact ⟨botPoint T, trivial, rfl⟩

theorem chartOpen_mono {T T' : Idx D} (f : T ⟶ T') : chartOpen T ≤ chartOpen T' := by
  rintro _ ⟨y, -, rfl⟩
  refine ⟨specMap (compositum_mono (subset_of_hom f)) y, trivial, ?_⟩
  rw [← specMap_comp_openChart f]; rfl

def eT (T : Idx D) : Γ(gluedScheme D, chartOpen T) ≅ CommRingCat.of (cmp T.1) :=
  (ιT T).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

theorem appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : g = f) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst hfg; rfl

theorem chartSectionsIso_conj_restrict {T T' : Idx D} (f : T ⟶ T') :
    (eT T').inv ≫ (gluedScheme D).presheaf.map (homOfLE (chartOpen_mono f)).op ≫ (eT T).hom =
      CommRingCat.ofHom (Subalgebra.inclusion (compositum_mono (subset_of_hom f))).toRingHom := by
  rw [eT, eT, Iso.trans_inv, Iso.trans_hom, Category.assoc, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE_assoc]
  have e1 : (⊤ : (Spec (CommRingCat.of (cmp T.1))).Opens) ≤ (specMap (compositum_mono (subset_of_hom f)) ≫ ιT T') ⁻¹ᵁ chartOpen T' := by
    rw [specMap_comp_openChart f]; exact fun x _ => chartOpen_mono f ⟨x, trivial, rfl⟩
  rw [appLE_congr (specMap_comp_openChart f) (chartOpen T') ⊤ _ e1, Scheme.Hom.comp_appLE, Category.assoc, Scheme.Hom.appIso_inv_app_assoc]
  have e2 : (⊤ : (Spec (CommRingCat.of (cmp T.1))).Opens) ≤ specMap (compositum_mono (subset_of_hom f)) ⁻¹ᵁ (ιT T' ⁻¹ᵁ chartOpen T') := e1
  rw [show (specMap (compositum_mono (subset_of_hom f))).appLE (ιT T' ⁻¹ᵁ chartOpen T') ⊤ e1 =
    (specMap (compositum_mono (subset_of_hom f))).appLE (ιT T' ⁻¹ᵁ chartOpen T') ⊤ e2 from rfl, Scheme.Hom.map_appLE_assoc]
  have key : ∀ e, (specMap (compositum_mono (subset_of_hom f))).appLE ⊤ ⊤ e = (specMap (compositum_mono (subset_of_hom f))).appTop := by
    intro e; exact Scheme.Hom.appLE_eq_app _
  rw [key, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
