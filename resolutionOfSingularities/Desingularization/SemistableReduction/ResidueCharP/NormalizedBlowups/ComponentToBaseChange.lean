import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentModelDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ImageFunctionFieldGeneration
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SectionsImage
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IrreducibleUniformizer
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ChartFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ModelOnImage
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkSubalgebraLocalization
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

attribute [local instance] isIntegral_image

theorem chart_congr {k : Type u} [Field k] (g : RankOneBase k) {G X₀ : Scheme.{u}} [IsIntegral G] {ψ ψ' : G ⟶ X₀} (h : ψ = ψ') {K : Type u} [Field K]
    [Algebra g.Eb K] (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (hU' : ψ' (genericPoint G) ∈ U) :
    Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU = Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ' φ U hU' := by subst h; rfl

theorem sectionToField_congr {G X₀ : Scheme.{u}} [IsIntegral G] {ψ ψ' : G ⟶ X₀} (h : ψ = ψ') {K : Type u} [Field K]
    (φ : G.functionField →+* K) (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) (hU' : ψ' (genericPoint G) ∈ U) (a : Γ(X₀, U)) :
    sectionToField ψ φ U hU a = sectionToField ψ' φ U hU' a := by subst h; rfl

def ofSeparatedOverValuationInteger {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : ValuedFunctionFieldModel S vk K)
    {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer) (pz : S ⟶ Spec (CommRingCat.of O')) [IsSeparated pz]
    (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k)) : SeparatedModel S vk K :=
  { M with
    sep := by
      rw [show Limits.terminal.from S = pz ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
      infer_instance
    kinG := fun c => ⟨pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ.symm c)), by
      have := hfn (κ.symm c)
      rw [RingEquiv.apply_symm_apply] at this
      exact this⟩ }

section
variable {k : Type u} [Field k] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (g : RankOneBase k) (ι : O →+* g.Eb) (hg : IsRankOneBaseFor O g ι)
  {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (CommRingCat.of O)) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f]
  {h : ℕ} (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
  (G : Fin h → Scheme.{u}) [∀ i, IsIntegral (G i)] (Mg : ∀ i, Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (G i) g.Eb (K i))
  (γ : ∀ i, G i ⟶ pullback f (Spec.map (CommRingCat.ofHom ι)))
  (hiso : IsIso (Sigma.desc γ))
  (hs : ∀ i, (Mg i).s = γ i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
  (𝒰 : Set X₀.affineOpens) (hcov : ∀ x : X₀, ∃ U ∈ 𝒰, x ∈ (U : X₀.Opens))
  (L₀ : DiscreteSubfieldOverFracField g) (L : ∀ i, FunctionFieldFormOverFracField g (K i)) (hlev : ∀ i, (L i).toDiscreteSubfieldOver = L₀)
  (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb) (hj : IsValuationRingOfDiscreteSubfield g ι L₀ O' j)
  (hc : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap O O')) = Spec.map (CommRingCat.ofHom ι))

noncomputable abbrev componentToBaseChange (i : Fin h) : G i ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
  γ i ≫ baseChangeMap f _ _ _ hc

include hs in
theorem componentToBaseChange_snd (i : Fin h) : componentToBaseChange g ι f G γ O' j hc i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
    (Mg i).s ≫ Spec.map (CommRingCat.ofHom j) := by
  rw [Category.assoc, baseChangeMap_snd, hs i, Category.assoc]

theorem componentToBaseChange_fst (i : Fin h) : componentToBaseChange g ι f G γ O' j hc i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
    γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι)) := by
  rw [Category.assoc, baseChangeMap_fst]

include hs in
theorem quasiCompact_componentToBaseChange (i : Fin h) : QuasiCompact (componentToBaseChange g ι f G γ O' j hc i) := by
  have h1 : QuasiCompact (componentToBaseChange g ι f G γ O' j hc i ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) := by
    rw [componentToBaseChange_snd g ι f K G Mg γ hs O' j hc i]
    have := (Mg i).qc
    infer_instance
  exact QuasiCompact.of_comp _ (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

variable [hq : ∀ i, QuasiCompact (componentToBaseChange g ι f G γ O' j hc i)]

include hg hiso hs hcov hlev hj in
theorem hasComponentModelsFromCharts_of_componentToBaseChange (h1B : AdjoinHasFormOverSubfield.{u})
    (hr : ∀ i z, imageFunctionFieldToField (Mg i) (componentToBaseChange g ι f G γ O' j hc i) z ∈ (L i).incl.fieldRange)
    (hsj : ∀ i (y : (L i).FormField), ∃ z, imageFunctionFieldToField (Mg i) (componentToBaseChange g ι f G γ O' j hc i) z = (L i).incl y)
    (hLU : ∀ i, ∀ U ∈ 𝒰, ∀ (hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens)) a,
      sectionToField (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU a ∈ (L i).incl.fieldRange)
    (hmeet : ∀ i, ∀ y ∈ ((⨅ (l : Fin h) (_ : l ≠ i), (componentToBaseChange g ι f G γ O' j hc l).ker).comap (componentToBaseChange g ι f G γ O' j hc i).ker.subschemeι).support,
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((componentToBaseChange g ι f G γ O' j hc i).ker.subschemeι y) = IsLocalRing.closedPoint O')
    (hnor : ∀ i (M : ValuedFunctionFieldModel (componentToBaseChange g ι f G γ O' j hc i).image (L i).valuation (L i).FormField) (x : (componentToBaseChange g ι f G γ O' j hc i).image),
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((componentToBaseChange g ι f G γ O' j hc i).imageι x) ≠ IsLocalRing.closedPoint O' →
        IsIntegrallyClosed (M.stalkSubalgebra x)) :
    HasComponentModelsFromCharts g f O' j h K (fun i => {A | ∃ U ∈ 𝒰, ∃ hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens),
      A = Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU}) L := by
  have hE : ∀ i, (L i).E = L₀.E := fun i => congrArg DiscreteSubfieldOver.E (hlev i)
  have hjE : ∀ i (x : g.Eb), (∃ y, j y = x) ↔ (x ∈ (L i).E ∧ g.vE x ≤ 1) := fun i x => by rw [hE i]; exact hj.2.2 x
  have hLN : IsLocallyNoetherian (pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
  have hζ := componentToBaseChange_snd g ι f K G Mg γ hs O' j hc
  let κ : ∀ i, O' ≃+* (L i).valuation.integer := fun i => equivValuationInteger (L i).toDiscreteSubfieldOver j hj.1 (hjE i)
  let M : ∀ i, ValuedFunctionFieldModel (componentToBaseChange g ι f G γ O' j hc i).image (L i).valuation (L i).FormField := fun i =>
    modelOnImage (L i).valuation (Mg i) (componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) j (hζ i)
      (L i).E.subtype (κ i) (fun _ => rfl) (L i).compat (hsj i)
  have hbase : ∀ i (y : O'), (L i).incl ((M i).baseFunction ((componentToBaseChange g ι f G γ O' j hc i).imageι ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y) = algebraMap g.Eb (K i) (j y) := fun i y =>
    inclusion_modelOnImage_baseFunction (L i).valuation (Mg i) (componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) _ j (hζ i) _ (κ i) (fun _ => rfl) (L i).compat (hsj i) y
  have hfn : ∀ i (y : O'), (M i).baseFunction ((componentToBaseChange g ι f G γ O' j hc i).imageι ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) y = algebraMap (L i).E (L i).FormField (κ i y : (L i).E) := fun i y =>
    modelOnImage_baseFunction (L i).valuation (Mg i) (componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) _ j (hζ i) _ (κ i) (fun _ => rfl) (L i).compat (hsj i) y
  refine ⟨hLN, fun i => (componentToBaseChange g ι f G γ O' j hc i).ker, fun i => isIntegral_image _, M, κ, ?_, fun _ _ => rfl, hfn, ?_, hmeet,
    fun i x hx => hnor i (M i) x hx, ?_⟩
  · have hqβ : QuasiCompact (baseChangeMap f _ _ _ hc) :=
      MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_baseChangeMap f _ _ _ hc).flip inferInstance
    rw [iInf_ker_comp_eq_ker G γ (baseChangeMap f _ _ _ hc)]
    exact ker_eq_bot_of_isPullback_of_flat (CommRingCat.ofHom j) hj.1 _ _ _ (isPullback_baseChangeMap f _ _ _ hc)
  · obtain ⟨ϖ', hϖ'⟩ := (hj.2.2 L₀.ϖ).2 ⟨L₀.mem, L₀.lt.le⟩
    refine ⟨ϖ', Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.irreducible_of_map_eq_uniformizer g.vE L₀.E j hj.1 hj.2.2 L₀.ϖ L₀.ne L₀.lt L₀.unif hϖ', fun i => ?_⟩
    apply (L i).incl.injective
    rw [hbase, hϖ', FunctionFieldFormOver.inclusion_uniformizerForm, show (L i).ϖ = L₀.ϖ from congrArg DiscreteSubfieldOver.ϖ (hlev i)]
  · intro i x
    obtain ⟨U, hU𝒰, hxU⟩ := hcov (((componentToBaseChange g ι f G γ O' j hc i).imageι ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) x)
    have hx : x ∈ (componentToBaseChange g ι f G γ O' j hc i).imageι ⁻¹ᵁ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⁻¹ᵁ U.1 := hxU
    have hη := SectionsImage.genericPoint_mem_of_mem hx
    have hUζ : ((componentToBaseChange g ι f G γ O' j hc i) ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (genericPoint (G i)) ∈ U.1 := by
      have h1 := hη
      rw [← toImage_genericPoint (componentToBaseChange g ι f G γ O' j hc i)] at h1
      have e : (componentToBaseChange g ι f G γ O' j hc i).imageι ((componentToBaseChange g ι f G γ O' j hc i).toImage (genericPoint (G i))) =
          (componentToBaseChange g ι f G γ O' j hc i) (genericPoint (G i)) := by
        rw [← Scheme.Hom.comp_apply, (componentToBaseChange g ι f G γ O' j hc i).toImage_imageι]
      show pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ((componentToBaseChange g ι f G γ O' j hc i) (genericPoint (G i))) ∈ U.1
      rw [← e]; exact h1
    have hUγ : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ U.1 := by
      rw [← componentToBaseChange_fst g ι f G γ O' j hc i]; exact hUζ
    refine ⟨_, ⟨U, hU𝒰, hUγ, rfl⟩, ?_⟩
    rw [← chart_congr g (componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ]
    have haff : IsAffineHom (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) :=
      (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback
        (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).flip inferInstance
    let MF : SeparatedModel (componentToBaseChange g ι f G γ O' j hc i).image (L i).valuation (L i).FormField :=
      ofSeparatedOverValuationInteger (M i) (κ i)
        ((componentToBaseChange g ι f G γ O' j hc i).imageι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (hfn i)
    have hA := sectionsImage_eq_restrictSubalgebra g (Mg i) f (componentToBaseChange g ι f G γ O' j hc i) (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) j (L i) MF h1B (hjE i)
      (fun z => embedding_imageFunctionFieldToLevelField (Mg i) (componentToBaseChange g ι f G γ O' j hc i) (L i).incl (hr i) z)
      (imageFunctionFieldToField_germ_appTop (Mg i) (componentToBaseChange g ι f G γ O' j hc i) _ j (hζ i)) U.2 hUζ hη
      (fun a => by rw [sectionToField_congr (componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ a]; exact hLU i U hU𝒰 hUγ a)
      (sectionToField_comp_eq_imageFunctionFieldToField_germ (Mg i) (componentToBaseChange g ι f G γ O' j hc i) _ U.1 hUζ)
      (imageFunctionFieldToField_germ_mem_subringClosure (Mg i) f (algebraMap O O') (componentToBaseChange g ι f G γ O' j hc i) j (hζ i) U.2 hUζ hη)
      (fun c => ⟨ι ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c), (hg.2.2.1 _).1, by
        rw [sectionToField_congr (componentToBaseChange_fst g ι f G γ O' j hc i) (Mg i).φ U.1 hUζ hUγ]
        have h1 : (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c) = c := by
          rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl
        have h2 := Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.sectionToField_appLE_eq_algebraMap g (ι : O →+* g.Eb) f (Mg i) (γ i) (hs i) U.1 hUγ le_top ((Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom c)
        rw [h1] at h2
        exact h2⟩)
    rw [← hA]
    exact SectionsImage.stalkSubalgebra_mem_spec MF ((isAffineOpen_preimage_pullbackFst f (algebraMap O O') U.2).preimage (componentToBaseChange g ι f G γ O' j hc i).imageι) hx

end
end Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage
