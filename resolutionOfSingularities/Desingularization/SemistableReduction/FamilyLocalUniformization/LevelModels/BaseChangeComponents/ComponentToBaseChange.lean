import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.EssentiallyFiniteTypeValuationRing
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ImageFunctionFieldGeneration
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SectionsSubalgebraComap
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IrreducibleUniformizer
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IntegralModelsOfComponents
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels

attribute [local instance] Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image

theorem chart_congr {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] {ψ ψ' : G ⟶ X₀} (h : ψ = ψ') {K : Type u} [Field K]
    [Algebra g.Eb K] (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (hU' : ψ' (genericPoint G) ∈ U) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ' φ U hU' := by
  subst h
  rfl

theorem sectionToField_congr {G X₀ : Scheme.{u}} [IsIntegral G] {ψ ψ' : G ⟶ X₀} (h : ψ = ψ') {K : Type u} [Field K]
    (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (hU' : ψ' (genericPoint G) ∈ U) (a : Γ(X₀, U)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ' φ U hU' a := by
  subst h
  rfl

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O]
  (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb) (hft : Algebra.EssFiniteType k O) (hg : Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι)
  {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
  {h : ℕ} (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
  (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
  (γ : ∀ i, G i ⟶ pullback f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb))))
  (hiso : IsIso (Sigma.desc γ))
  (hs : ∀ i, (Mg i).s = γ i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb))))
  (𝒰 : Set X₀.affineOpens) (hcov : ∀ x : X₀, ∃ U ∈ 𝒰, x ∈ (U : X₀.Opens))
  (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (hlev : ∀ i, (L i).toDiscretelyValuedSubfield = L₀)
  (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb) (hj : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j)
  (hc : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) = Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))

noncomputable abbrev componentToBaseChange (i : Fin h) : G i ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
  γ i ≫ Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap f _ _ _ hc

include hs in
theorem componentToBaseChange_snd (i : Fin h) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
    (Mg i).s ≫ Spec.map (CommRingCat.ofHom j) := by
  rw [Category.assoc, Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap_snd, hs i, Category.assoc]

theorem componentToBaseChange_fst (i : Fin h) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
    γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb))) := by
  rw [Category.assoc, Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap_fst]

include hs in
theorem quasiCompact_componentToBaseChange (i : Fin h) : QuasiCompact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) := by
  have h1 : QuasiCompact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_snd g ι f K G Mg γ hs O' j hc i]
    have := (Mg i).qc
    infer_instance
  exact QuasiCompact.of_comp _ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

variable [hq : ∀ i, QuasiCompact (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i)]

include hft hg hiso hs hcov hlev hj in
theorem baseChangeComponentsAreLevelModels_of_isIntegrallyClosed
    (hr : ∀ i z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) z ∈ (L i).incl.fieldRange)
    (hsj : ∀ i (y : (L i).formField), ∃ z, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) z = (L i).incl y)
    (hLU : ∀ i, ∀ U ∈ 𝒰, ∀ (hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens)) a,
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU a ∈ (L i).incl.fieldRange)
    (hmeet : ∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc l).ker).comap (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).ker.subschemeι).support,
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).ker.subschemeι y) = IsLocalRing.closedPoint O')
    (hnor : ∀ i (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).image k (L i).formField) (x : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).image),
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι x) ≠ IsLocalRing.closedPoint O' →
        IsIntegrallyClosed (M.stalkSubalgebra x)) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseChangeComponentsAreLevelModels g f O' j h K (fun i => {A | ∃ U ∈ 𝒰, ∃ hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ (U : X₀.Opens),
      A = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (Mg i).φ U hU}) L := by
  have hκ : ∀ c : k, j (((algebraMap O O').comp (algebraMap k O)) c) = algebraMap k g.Eb c := fun c => by
    rw [RingHom.comp_apply, hj.2.1, AlgHom.commutes]
  have hE : ∀ i, (L i).E = L₀.E := fun i => congrArg Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.E (hlev i)
  have hjE : ∀ i (x : g.Eb), (∃ y, j y = x) ↔ (x ∈ (L i).E ∧ g.vE x ≤ 1) := fun i x => by rw [hE i]; exact hj.2.2 x
  have hLN : IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
  have hζ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_snd g ι f K G Mg γ hs O' j hc
  let M : ∀ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).image k (L i).formField := fun i =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldModel (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) j (hζ i)
      ((algebraMap O O').comp (algebraMap k O)) hκ (L i).compat (hsj i)
  have hbase : ∀ i (y : O'), (L i).incl ((M i).baseFunction ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y) = algebraMap g.Eb (K i) (j y) := fun i y =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldModel_baseFunction (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) _ j (hζ i) _ hκ (L i).compat (hsj i) y
  have hkc : ∀ i (c : k), (M i).baseFunction ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (((algebraMap O O').comp (algebraMap k O)) c) = algebraMap k (L i).formField c := fun i c =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldModel_baseFunction_constant (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) _ j (hζ i) _ hκ (L i).compat (hsj i) c
  refine ⟨hLN, fun i => (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).ker, fun i => Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isIntegral_image _, M, ?_, ?_, hkc, hbase, ?_, hmeet,
    fun i x hx => hnor i (M i) x hx, ?_⟩
  · have hqβ : QuasiCompact (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap f _ _ _ hc) :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isPullback_baseChangeMap f _ _ _ hc).flip inferInstance
    rw [Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.iInf_ker_comp_eq_ker G γ (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.baseChangeMap f _ _ _ hc)]
    exact Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.ker_eq_bot_of_isPullback_of_flat (CommRingCat.ofHom j) hj.1 _ _ _ (Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.isPullback_baseChangeMap f _ _ _ hc)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeRingHom_of_isValuationRingOfSubfield hft g ι hg L₀ O' j hj
  · obtain ⟨ϖ', hϖ'⟩ := (hj.2.2 L₀.ϖ).2 ⟨L₀.mem, L₀.lt.le⟩
    refine ⟨ϖ', Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.irreducible_of_map_eq_uniformizer g.vE L₀.E.toSubfield j hj.1 hj.2.2 L₀.ϖ L₀.ne L₀.lt L₀.unif hϖ', fun i => ?_⟩
    apply (L i).incl.injective
    rw [hbase, hϖ', Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_formUniformizer_eq_uniformizer, show (L i).ϖ = L₀.ϖ from congrArg Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.ϖ (hlev i)]
  · intro i x
    obtain ⟨U, hU𝒰, hxU⟩ := hcov (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) x)
    have hx : x ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⁻¹ᵁ U.1 := hxU
    have hη := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.genericPoint_mem hx
    have hUζ : ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (genericPoint (G i)) ∈ U.1 := by
      have h1 := hη
      rw [← Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents.toImage_genericPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i)] at h1
      have e : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).toImage (genericPoint (G i))) =
          (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (genericPoint (G i)) := by
        rw [← Scheme.Hom.comp_apply, (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).toImage_imageι]
      show pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (genericPoint (G i))) ∈ U.1
      rw [← e]
      exact h1
    have hUγ : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) (genericPoint (G i)) ∈ U.1 := by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_fst g ι f G γ O' j hc i]
      exact hUζ
    refine ⟨_, ⟨U, hU𝒰, hUγ, rfl⟩, ?_⟩
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.chart_congr g (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ]
    have haff : IsAffineHom (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) :=
      (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback
        (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).flip inferInstance
    let MF : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).image k (L i).formField :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ofSeparatedOverSpec (M i) ((algebraMap O O').comp (algebraMap k O))
        ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (hkc i)
    have hA := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionsSubalgebra_eq_comapSubalgebra_chart g (Mg i) f (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) j (L i) MF (hjE i)
      (fun z => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.embedding_imageFunctionFieldToLevelField (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) z)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_appTop (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) _ j (hζ i)) U.2 hUζ hη
      (fun a => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionToField_congr (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ a]; exact hLU i U hU𝒰 hUγ a)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionToField_comp_eq_imageFunctionFieldToField_germ (Mg i) (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) _ U.1 hUζ)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.imageFunctionFieldToField_germ_mem_subringClosure (Mg i) f (algebraMap O O') (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i) j (hζ i) U.2 hUζ hη)
      (fun c => ⟨ι ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c), (hg.2.2.1 _).1, by
        rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.sectionToField_congr (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ]
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c) = c := by
          rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
        have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_appLE_eq_algebraMap g (ι : O →+* g.Eb) f (Mg i) (γ i) (hs i) U.1 hUγ le_top ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c)
        rw [h1] at h2
        exact h2⟩)
    rw [← hA]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_mem_spec MF ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.isAffineOpen_preimage_pullbackFst f (algebraMap O O') U.2).preimage (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents.componentToBaseChange g ι f G γ O' j hc i).imageι) hx

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.BaseChangeComponents
