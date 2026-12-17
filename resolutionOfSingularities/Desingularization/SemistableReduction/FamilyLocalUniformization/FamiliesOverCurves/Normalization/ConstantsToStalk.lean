import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.ModelsOverCurve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
namespace StalkEssFiniteTypeResidueFieldSurjective

theorem specMap_constantsToStalk {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (CommRingCat.of k)) (s : S) :
    Spec.map (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s)) = S.fromSpecStalk s ≫ σ := by
  apply ext_of_isAffine
  have e : (homOfLE le_top : (⊤ : (Spec (S.presheaf.stalk s)).Opens) ⟶ ⊤) = 𝟙 _ := rfl
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Scheme.ΓSpecIso_naturality, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop, e, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hk : CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s) =
      (Scheme.ΓSpecIso _).inv ≫ σ.appTop ≫ S.presheaf.germ ⊤ s trivial := rfl
  rw [hk, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]

theorem essFiniteType_constantsToStalk {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType σ] (s : S) : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s).EssFiniteType := by
  have e : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (σ s) trivial ≫ σ.stalkMap s).hom := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply σ ⊤ s trivial _).symm
  have hC : (σ.stalkMap s).hom.EssFiniteType := LocallyOfFiniteType.stalkMap σ s
  have hB : ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (σ s) trivial).hom.EssFiniteType := by
    have hU := isAffineOpen_top (Spec (CommRingCat.of k))
    let : Algebra _ _ := ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (σ s) trivial).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨σ s, trivial⟩
    exact Algebra.EssFiniteType.of_isLocalization _ (hU.primeIdealOf ⟨σ s, trivial⟩).asIdeal.primeCompl
  have hA : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom.EssFiniteType := by
    refine RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_surjective _ ?_)
    exact ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  rw [e, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact hA.comp (hB.comp hC)

end StalkEssFiniteTypeResidueFieldSurjective

theorem stalkEssFiniteTypeResidueFieldSurjective : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkEssFiniteTypeResidueFieldSurjective.{u} := by
  intro k _ _ S σ _ s
  let := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s).toAlgebra
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkEssFiniteTypeResidueFieldSurjective.essFiniteType_constantsToStalk σ s, fun hs => ?_⟩
  have hφ := SpecMap_residueFieldIsoBase_inv σ s hs
  have e2 : CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s) ≫ S.residue s = (residueFieldIsoBase σ s hs).inv := by
    apply Spec.map_injective
    rw [hφ, Spec.map_comp, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.StalkEssFiniteTypeResidueFieldSurjective.specMap_constantsToStalk, Scheme.fromSpecResidueField, Category.assoc]
  have hbij : Function.Bijective (residueFieldIsoBase σ s hs).inv.hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  rw [← e2] at hbij
  exact hbij.2

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
