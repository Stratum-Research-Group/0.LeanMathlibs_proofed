import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ImageFunctionField
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ValuationIntegralSections
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart

attribute [local instance] Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image

section
variable {Eb K : Type u} [Field Eb] [Field K] [Algebra Eb K] {G X' X₀ : Scheme.{u}} [IsIntegral G] (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G Eb K)
  (ζ : G ⟶ X') [QuasiCompact ζ] (p : X' ⟶ X₀)

theorem genericPoint_image_mem_preimage (V : X'.Opens) (hV : ζ (genericPoint G) ∈ V) : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ V := by
  rw [← Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.toImage_genericPoint ζ]
  show ζ.imageι (ζ.toImage (genericPoint G)) ∈ V
  rw [← Scheme.Hom.comp_apply, ζ.toImage_imageι]
  exact hV

theorem sectionToField_comp_eq_imageFunctionFieldToField_germ (U : X₀.Opens) (hU : (ζ ≫ p) (genericPoint G) ∈ U) (a : Γ(X₀, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (ζ ≫ p) Mg.φ U hU a =
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ p ⁻¹ᵁ U) (genericPoint ζ.image) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.genericPoint_image_mem_preimage ζ (p ⁻¹ᵁ U) hU)).hom
        ((ζ.imageι.app (p ⁻¹ᵁ U)).hom ((p.app U).hom a))) := by
  show Mg.φ _ = Mg.φ ((Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField ζ).hom _)
  rw [Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.imageFunctionFieldToFunctionField_germ ζ (p ⁻¹ᵁ U) hU]
  congr 1
  rw [Scheme.Hom.stalkMap_comp]
  show (ζ.stalkMap (genericPoint G)).hom ((p.stalkMap (ζ (genericPoint G))).hom _) = _
  congr 1
  exact Scheme.Hom.germ_stalkMap_apply p U (ζ (genericPoint G)) hU a

theorem sectionToField_mem_range_imageFunctionFieldToField (ψ : G ⟶ X₀) (hψ : ζ ≫ p = ψ) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ Mg.φ U hU a ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ) := by
  subst hψ
  exact ⟨_, (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionToField_comp_eq_imageFunctionFieldToField_germ Mg ζ p U hU a).symm⟩

theorem comp_appTop_germ_eq_appLE_app_germ {S : Scheme.{u}} (q : X' ⟶ S) (V : X'.Opens) (hη : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ V) (e : V ≤ q ⁻¹ᵁ ⊤) :
    (ζ.imageι ≫ q).appTop ≫ ζ.image.presheaf.germ ⊤ (genericPoint ζ.image) trivial =
      q.appLE ⊤ V e ≫ ζ.imageι.app V ≫ ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ V) (genericPoint ζ.image) hη := by
  rw [ζ.imageι.app_eq_appLE, ← Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE, Category.assoc,
    TopCat.Presheaf.germ_res]
  rfl

theorem comp_appTop_germ_eq_appLE_app_germ_apply {S : Scheme.{u}} (q : X' ⟶ S) (V : X'.Opens) (hη : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ V) (e : V ≤ q ⁻¹ᵁ ⊤)
    (c : Γ(S, ⊤)) :
    (ζ.image.presheaf.germ ⊤ (genericPoint ζ.image) trivial).hom ((ζ.imageι ≫ q).appTop.hom c) =
      (ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ V) (genericPoint ζ.image) hη).hom ((ζ.imageι.app V).hom ((q.appLE ⊤ V e).hom c)) :=
  congrArg (fun m : Γ(S, ⊤) ⟶ ζ.image.presheaf.stalk (genericPoint ζ.image) => m.hom c) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.comp_appTop_germ_eq_appLE_app_germ ζ q V hη e)

end

section
variable {O O' Eb K : Type u} [CommRing O] [CommRing O'] [Field Eb] [Field K] [Algebra Eb K] {G X₀ : Scheme.{u}} [IsIntegral G]
  (Mg : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G Eb K) (f : X₀ ⟶ Spec (CommRingCat.of O)) (ρ : O →+* O')
  (ζ : G ⟶ pullback f (Spec.map (CommRingCat.ofHom ρ))) [QuasiCompact ζ] (j : O' →+* Eb)
  (hζ : ζ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) = Mg.s ≫ Spec.map (CommRingCat.ofHom j))

theorem isAffineOpen_preimage_pullbackFst {U : X₀.Opens} (hA : IsAffineOpen U) :
    IsAffineOpen (pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U) := by
  have : IsAffineHom (pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) :=
    (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback
      (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ρ))).flip inferInstance
  exact hA.preimage _

include hζ in
theorem imageFunctionFieldToField_germ_mem_subringClosure {U : X₀.Opens} (hA : IsAffineOpen U)
    (hU : (ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U)
    (hη : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U)
    (b : Γ(ζ.image, ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U) (genericPoint ζ.image) hη).hom b) ∈
      Subring.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) Mg.φ U hU) ∪
        Set.range fun y : O' => algebraMap Eb K (j y)) := by
  obtain ⟨w, rfl⟩ := ζ.imageι.app_surjective _ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isAffineOpen_preimage_pullbackFst f ρ hA) b
  set fst := pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hfst
  set snd := pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) with hsnd
  set T := Subring.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (ζ ≫ fst) Mg.φ U hU) ∪ Set.range fun y : O' => algebraMap Eb K (j y)) with hT
  let θ : Γ(pullback f (Spec.map (CommRingCat.ofHom ρ)), fst ⁻¹ᵁ U) →+* K :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ).comp ((ζ.image.presheaf.germ (ζ.imageι ⁻¹ᵁ fst ⁻¹ᵁ U) (genericPoint ζ.image) hη).hom.comp
      (ζ.imageι.app (fst ⁻¹ᵁ U)).hom)
  have H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom ρ)) := IsPullback.of_hasPullback _ _
  have hUY : fst ⁻¹ᵁ U = fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ ⊤ := by simp
  have hpo := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _) (isAffineOpen_top _) hA)
  have hle : Subring.closure (Set.range (fst.appLE U (fst ⁻¹ᵁ U) (by simp)).hom ∪
      Set.range (snd.appLE ⊤ (fst ⁻¹ᵁ U) (by simp)).hom) ≤ T.comap θ := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · refine Subring.subset_closure (Or.inl ⟨a, ?_⟩)
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionToField_comp_eq_imageFunctionFieldToField_germ Mg ζ fst U hU a, Scheme.Hom.appLE_eq_app]
      rfl
    · refine Subring.subset_closure (Or.inr ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom c, ?_⟩)
      show algebraMap Eb K (j _) = θ _
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_appTop Mg ζ snd j hζ]
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom c) = c := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [h1]
      exact congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.comp_appTop_germ_eq_appLE_app_germ_apply ζ snd (fst ⁻¹ᵁ U) hη _ c)
  have hθ : ∀ w, θ w ∈ T := fun w => hle (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.closure_range_union_range_eq_top_of_isPushout hpo]; trivial)
  exact hθ _

include hζ in
theorem imageFunctionFieldToField_mem_closure_comp_fst {U : X₀.Opens} (hA : IsAffineOpen U)
    (hU : (ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) (z : ζ.image.functionField) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z ∈ Subfield.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) Mg.φ U hU) ∪
      Set.range fun y : O' => algebraMap Eb K (j y)) := by
  have hW : IsAffineOpen (ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U) :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isAffineOpen_preimage_pullbackFst f ρ hA).preimage ζ.imageι
  have hη : genericPoint ζ.image ∈ ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.genericPoint_image_mem_preimage ζ _ hU
  have : Nonempty (ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U : ζ.image.Opens) :=
    ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen ζ.image _ hW
  have hall : ∀ a : Γ(ζ.image, ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U),
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ (algebraMap _ ζ.image.functionField a) ∈
        Subfield.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) Mg.φ U hU) ∪
          Set.range fun y : O' => algebraMap Eb K (j y)) := fun a =>
    (Subring.closure_le (t := (Subfield.closure _).toSubring)).2 Subfield.subset_closure
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_mem_subringClosure Mg f ρ ζ j hζ hA hU hη a)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
    (A := Γ(ζ.image, ζ.imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ U)) z
  rw [map_div₀]
  exact Subfield.div_mem _ (hall a) (hall b)

include hζ in
theorem imageFunctionFieldToField_mem_closure (ψ : G ⟶ X₀) (hψ : ζ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) = ψ) {U : X₀.Opens} (hA : IsAffineOpen U)
    (hU : ψ (genericPoint G) ∈ U) (z : ζ.image.functionField) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField Mg ζ z ∈ Subfield.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ Mg.φ U hU) ∪ Set.range fun y : O' => algebraMap Eb K (j y)) := by
  subst hψ
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_mem_closure_comp_fst Mg f ρ ζ j hζ hA hU z

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
