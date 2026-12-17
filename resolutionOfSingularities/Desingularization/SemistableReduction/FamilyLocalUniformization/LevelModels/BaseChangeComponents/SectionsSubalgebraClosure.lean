import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.DisjointUnionImmersions
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart Desingularization.SemistableReduction.SchemeModels

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] {G X₀ : Scheme.{u}} [IsIntegral G] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G E K) (ψ : G ⟶ X₀)

theorem sectionToField_eq_sectionsToField_app (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ M.φ U hU a = Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M (ψ ⁻¹ᵁ U) hU ((ψ.app U).hom a) :=
  congrArg M.φ (Scheme.Hom.germ_stalkMap_apply ψ U (genericPoint G) hU a)

theorem sectionToField_mem_sectionsSubalgebra (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (a : Γ(X₀, U)) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ M.φ U hU a ∈ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M (ψ ⁻¹ᵁ U) hU :=
  ⟨_, (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_eq_sectionsToField_app M ψ U hU a).symm⟩

end

section
variable {O E K : Type u} [CommRing O] [Field E] [Field K] [Algebra E K] (ρ : O →+* E) {G X₀ : Scheme.{u}} [IsIntegral G]
  (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel G E K) (γ : G ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ρ)))

theorem structureMorphism_appLE_eq (hs : M.s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) (W : (Limits.pullback f (Spec.map (CommRingCat.ofHom ρ))).Opens)
    (e1 : γ ⁻¹ᵁ W ≤ M.s ⁻¹ᵁ ⊤) (e2 : W ≤ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) ⁻¹ᵁ ⊤) :
    M.s.appLE ⊤ (γ ⁻¹ᵁ W) e1 = (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ))).appLE ⊤ W e2 ≫ γ.app W := by
  have key : ∀ (s : G ⟶ Spec (CommRingCat.of E)) (e1 : γ ⁻¹ᵁ W ≤ s ⁻¹ᵁ ⊤), s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) →
      s.appLE ⊤ (γ ⁻¹ᵁ W) e1 = (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ))).appLE ⊤ W e2 ≫ γ.app W := by
    rintro s e1 rfl
    rw [γ.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact key M.s e1 hs

theorem mem_closure_range_sectionToField_of_mem_sectionsSubalgebra [IsClosedImmersion γ] (hs : M.s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)))
    {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U)
    {y : K} (hy : y ∈ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M ((γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) ⁻¹ᵁ U) hU) :
    y ∈ Subring.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU) ∪ Set.range (algebraMap E K)) := by
  set fst := Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hfst
  set snd := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) with hsnd
  set T := Subring.closure (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ ≫ fst) M.φ U hU) ∪ Set.range (algebraMap E K)) with hT
  have : IsAffineHom fst :=
    (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ρ))).flip inferInstance
  have hW : IsAffineOpen (fst ⁻¹ᵁ U) := hA.preimage fst
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := γ.app_surjective (fst ⁻¹ᵁ U) hW z
  have H : IsPullback fst snd f (Spec.map (CommRingCat.ofHom ρ)) := IsPullback.of_hasPullback _ _
  have hUY : fst ⁻¹ᵁ U = fst ⁻¹ᵁ U ⊓ snd ⁻¹ᵁ ⊤ := by simp
  have hpo := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U) le_top le_top hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_top le_top hUY (isAffineOpen_top _) (isAffineOpen_top _) hA)
  have hw : w ∈ Subring.closure (Set.range (fst.appLE U (fst ⁻¹ᵁ U) (by simp)).hom ∪
      Set.range (snd.appLE ⊤ (fst ⁻¹ᵁ U) (by simp)).hom) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.closure_range_union_range_eq_top_of_isPushout hpo]; trivial
  let θ : Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom ρ)), fst ⁻¹ᵁ U) →+* K :=
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M ((γ ≫ fst) ⁻¹ᵁ U) hU).comp (γ.app (fst ⁻¹ᵁ U)).hom
  have hle : Subring.closure (Set.range (fst.appLE U (fst ⁻¹ᵁ U) (by simp)).hom ∪
      Set.range (snd.appLE ⊤ (fst ⁻¹ᵁ U) (by simp)).hom) ≤ T.comap θ := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · refine Subring.subset_closure (Or.inl ⟨a, ?_⟩)
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_eq_sectionsToField_app M (γ ≫ fst) U hU a, Scheme.Hom.appLE_eq_app]
      rfl
    · refine Subring.subset_closure (Or.inr ⟨(Scheme.ΓSpecIso (CommRingCat.of E)).hom.hom c, ?_⟩)
      rw [← Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField_algebraMap M ((γ ≫ fst) ⁻¹ᵁ U) hU]
      have h1 : (Scheme.ΓSpecIso (CommRingCat.of E)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of E)).hom.hom c) = c := by
        rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
      rw [h1]
      exact congrArg (fun m : Γ(Spec (CommRingCat.of E), ⊤) ⟶ Γ(G, γ ⁻¹ᵁ fst ⁻¹ᵁ U) => Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M (γ ⁻¹ᵁ fst ⁻¹ᵁ U) hU (m.hom c))
        (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.structureMorphism_appLE_eq ρ f M γ hs (fst ⁻¹ᵁ U) (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.le_structureMorphism_preimage_top M _) (by simp))
  exact hle hw

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
