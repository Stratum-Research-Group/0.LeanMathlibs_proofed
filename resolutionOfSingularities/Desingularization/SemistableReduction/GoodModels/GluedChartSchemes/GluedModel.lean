import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.GluedStructureMorphism
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkSubalgebraLocalization

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Opposite
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_mem_chartOpen (x : gluedScheme D) : ∃ T : Idx D, x ∈ chartOpen T := by
  obtain ⟨T, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (dgm D) x
  exact ⟨T, y, trivial, rfl⟩

theorem germ_top_eq_chartGerm (T : Idx D) (a : Γ(gluedScheme D, ⊤)) :
    ((gluedScheme D).presheaf.germ ⊤ (genericPoint (gluedScheme D)) trivial).hom a =
      chartGerm T ((gluedScheme D).presheaf.map (homOfLE (le_top : chartOpen T ≤ ⊤)).op a) := by
  simp only [chartGerm]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res]

variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

theorem compositumStructureMap_coe (T : Idx D) (z : O) :
    ((ConcreteCategory.hom (CommRingCat.ofHom ((algebraMap vk.integer (cmp T.1)).comp θ)) z : cmp T.1) : Ks) =
      algebraMap k Ks ((θ z : vk.integer) : k) := rfl

theorem chartSectionsIso_toSpecBase_appTop (T : Idx D) :
    (Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ (GluedSchemeToSpecBase θ).appTop ≫
      (gluedScheme D).presheaf.map (homOfLE (le_top : chartOpen T ≤ ⊤)).op ≫ (eT T).hom =
      CommRingCat.ofHom ((algebraMap vk.integer (cmp T.1)).comp θ) := by
  rw [eT, Iso.trans_hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc]
  have e1 : (⊤ : (Spec (CommRingCat.of (cmp T.1))).Opens) ≤ (ιT T ≫ GluedSchemeToSpecBase θ) ⁻¹ᵁ ⊤ := le_top
  have h1 : (GluedSchemeToSpecBase θ).appTop ≫ (ιT T).appLE ⊤ ⊤ le_top = (ιT T ≫ GluedSchemeToSpecBase θ).appLE ⊤ ⊤ e1 :=
    (Scheme.Hom.comp_appLE _ _ _ _ _).symm
  have e2 : (⊤ : (Spec (CommRingCat.of (cmp T.1))).Opens) ≤ (toO θ T) ⁻¹ᵁ ⊤ := le_top
  rw [reassoc_of% h1, appLE_congr (openChart_comp_toSpecBase θ T).symm ⊤ ⊤ e2 e1]
  have h2 : (toO θ T).appLE ⊤ ⊤ e2 = (toO θ T).appTop := Scheme.Hom.appLE_eq_app _
  rw [h2, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

theorem functionFieldEquiv_germ_toSpecBase_appTop (y : O) :
    functionFieldEquiv D (((gluedScheme D).presheaf.germ ⊤ (genericPoint (gluedScheme D)) trivial).hom
      ((GluedSchemeToSpecBase θ).appTop ((Scheme.ΓSpecIso (CommRingCat.of O)).inv y))) = algebraMap k Ks ((θ y : vk.integer) : k) := by
  rw [germ_top_eq_chartGerm (baseIndex D), functionFieldEquiv_chartGerm, sectionsToCompositum_apply]
  have h2 := ConcreteCategory.congr_hom (chartSectionsIso_toSpecBase_appTop θ (baseIndex D)) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  rw [h2]
  exact compositumStructureMap_coe θ _ y

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def MB (D : Charts vk Ks) : Desingularization.SemistableReduction.LevelIdeals.ValuedFunctionFieldModel (gluedScheme D) vk Ks where
  φ := (functionFieldEquiv D).toRingHom
  bij := (functionFieldEquiv D).bijective
  kin x c := by
    obtain ⟨T, hx⟩ := exists_mem_chartOpen x
    refine ⟨((gluedScheme D).presheaf.germ (chartOpen T) x hx).hom ((sectionsToCompositum T).symm (algebraMap vk.integer (cmp T.1) c)), ?_⟩
    rw [Desingularization.SemistableReduction.BlowupModels.SectionsImage.stalkToFunctionField_germ]
    have h := functionFieldEquiv_chartGerm T ((sectionsToCompositum T).symm (algebraMap vk.integer (cmp T.1) c))
    rw [RingEquiv.apply_symm_apply] at h
    exact h

def gluedSeparatedModel (D : Charts vk Ks) : Desingularization.SemistableReduction.BlowupModels.SeparatedModel (gluedScheme D) vk Ks :=
  { MB D with
    sep := by
      haveI := isSeparated_toSpecBase (D := D) (RingHom.id vk.integer)
      rw [show terminal.from (gluedScheme D) = GluedSchemeToSpecBase (D := D) (RingHom.id vk.integer) ≫ terminal.from _ from
        terminal.hom_ext _ _]
      infer_instance
    kinG := fun c => ⟨(GluedSchemeToSpecBase (D := D) (RingHom.id vk.integer)).appTop ((Scheme.ΓSpecIso _).inv c),
      functionFieldEquiv_germ_toSpecBase_appTop (RingHom.id vk.integer) c⟩ }

theorem modelSections_chartOpen_eq_compositum (T : Idx D) (hη : genericPoint (gluedScheme D) ∈ chartOpen T) : Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage (gluedSeparatedModel D) (chartOpen T) hη = cmp T.1 := by
  ext z
  rw [Desingularization.SemistableReduction.BlowupModels.SectionsImage.mem_sectionsImage_iff]
  constructor
  · rintro ⟨a, rfl⟩
    show functionFieldEquiv D (chartGerm T a) ∈ cmp T.1
    rw [functionFieldEquiv_chartGerm]; exact (sectionsToCompositum T a).2
  · intro hz
    refine ⟨(sectionsToCompositum T).symm ⟨z, hz⟩, ?_⟩
    show functionFieldEquiv D (chartGerm T _) = z
    rw [functionFieldEquiv_chartGerm, RingEquiv.apply_symm_apply]

theorem compositum_singleton {A : Subalgebra vk.integer Ks} (hA : A ∈ D.s) : cmp (Idx.one hA).1 = A := by
  show (⨆ B ∈ ({A} : Finset (Subalgebra vk.integer Ks)), B) = A
  simp

theorem modelSpace_eq_iUnion_spec : (gluedSeparatedModel D).toValuedFunctionFieldModel.stalkSpace = ⋃ A ∈ D.s, spec A := by
  ext R
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨T, hx⟩ := exists_mem_chartOpen x
    have h := Desingularization.SemistableReduction.BlowupModels.SectionsImage.stalkSubalgebra_mem_spec (gluedSeparatedModel D) (isAffineOpen_chartOpen T) hx
    rw [modelSections_chartOpen_eq_compositum] at h
    obtain ⟨q, hq, he⟩ := h
    obtain ⟨A, hA⟩ := T.ne
    rw [he]
    exact Set.mem_biUnion (T.sub hA) (localizationAt_compositum_mem_spec T hq hA)
  · intro hR
    obtain ⟨A, hA, hR⟩ := Set.mem_iUnion₂.1 hR
    have h : R ∈ spec (Desingularization.SemistableReduction.BlowupModels.SectionsImage.sectionsImage (gluedSeparatedModel D) (chartOpen (Idx.one hA)) (genericPoint_mem_chartOpen _)) := by
      rw [modelSections_chartOpen_eq_compositum, compositum_singleton]; exact hR
    obtain ⟨x, -, hx⟩ := Desingularization.SemistableReduction.BlowupModels.SectionsImage.exists_stalkSubalgebra_eq_of_mem_spec (gluedSeparatedModel D) (isAffineOpen_chartOpen _) (genericPoint_mem_chartOpen _) h
    exact ⟨x, hx⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
