import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.VarietiesExtendingGenericFiber
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedModels
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.BaseChangeMap
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ComponentToBaseChange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.BaseChangeFieldRange
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SupportClosedPoint
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegrallyClosedStalkSubalgebra
import Mathlib
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedModelsOfSubfieldForms
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizationPointsRestriction
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedClosureVariety
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableComponents
import Desingularization.SemistableReduction.FormDescent.Toroidalization.NormalizedComponentModels
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionOfFiniteNormalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.GenericFiberDisjointUnion
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.NormalizedBlowups.ComponentModelOnImage Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

theorem existsChartsForComponentModels_of_fieldFormExistsOverSubfield (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) : ExistsChartsForComponentModels.{u} := by
  classical
  intro p _ k _ _ _ O _ _ _ g ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn
  have hcs : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, hcov⟩ := exists_finset_affineOpens_cover X₀
  have hLb : ∀ i, Nonempty (FunctionFieldFormOverFracField g (K i)) := fun i => by
    obtain ⟨s, hs'⟩ := hF i
    exact hex k g g.F₀ (K i) (isDiscreteAlgebraicBase_baseSubfield g) (IntermediateField.fg_top_iff.1 ⟨s, hs'⟩)
  choose L₁ _ hL₁ using fun i => eventually_sectionToField_mem_fieldRange_finset hdir g ι f (Mg i) (γ i) (mem_baseSubfield_of_isRankOneBaseFor hg) (hs i) t (hLb i).some
  refine ⟨fun i => {A | ∃ U ∈ (t : Set X₀.affineOpens), ∃ hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens),
      A = Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU}, L₁, fun i => ?_, ?_, ?_⟩
  · refine (t.finite_toSet.image fun U : X₀.affineOpens =>
      if hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens) then
        Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU else ⊥).subset ?_
    rintro A ⟨U, hUt, hU, rfl⟩
    exact ⟨U, hUt, dif_pos hU⟩
  · rintro i A ⟨U, -, hU, rfl⟩
    exact ⟨U, hU, rfl⟩
  · intro L₀ L hle hlev O' _ _ _ _ j hj
    have hc := spec_map_comp_eq_of_isValuationRingOfDiscreteSubfield hj
    have hq : ∀ i, QuasiCompact (componentToBaseChange g ι f G γ O' j hc i) := quasiCompact_componentToBaseChange g ι f K G Mg γ hs O' j hc
    have hLU : ∀ i, ∀ U ∈ (t : Set X₀.affineOpens), ∀ (hU : (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)) ∈ (U : X₀.Opens)) a,
        sectionToField (γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (Mg i).φ U hU a ∈ (L i).incl.fieldRange :=
      fun i U hU => hL₁ i (L i) (hle i) U hU
    have hfield : ∀ i, (∀ z, imageFunctionFieldToField (Mg i) (componentToBaseChange g ι f G γ O' j hc i) z ∈ (L i).incl.fieldRange) ∧
        ∀ y : (L i).FormField, ∃ z, imageFunctionFieldToField (Mg i) (componentToBaseChange g ι f G γ O' j hc i) z = (L i).incl y := by
      intro i
      obtain ⟨U, hUt, hU⟩ := hcov ((γ i ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ι))) (genericPoint (G i)))
      exact mem_fieldRange_and_surjective_baseChangeMap f (Mg i) (γ i) (hs i) j (L i) (by rw [hlev i]; exact hj) hc U.2 hU
        (chartFGAndHasFractionField p k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn i U hU).2 (hLU i U hUt hU)
    have hRg : ∀ i, Set.range (imageFunctionFieldToField (Mg i) (componentToBaseChange g ι f G γ O' j hc i)) = Set.range (L i).incl := by
      intro i
      ext y
      constructor
      · rintro ⟨z, rfl⟩; exact RingHom.mem_fieldRange.1 ((hfield i).1 z)
      · rintro ⟨w, rfl⟩; exact (hfield i).2 w
    have hM : ∀ i l, i ≠ l → ∀ y, y ∈ (componentToBaseChange g ι f G γ O' j hc i).ker.support → y ∈ (componentToBaseChange g ι f G γ O' j hc l).ker.support →
        pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y = IsLocalRing.closedPoint O' := fun i l hil y hi hl =>
      eq_closedPoint_of_mem_support_ker_of_ne Mg γ (baseChangeMap f _ _ _ hc) _ _ j (isPullback_baseChangeMap f _ _ _ hc) hs hj.1 L
        (fun i x hx hx1 => (hj.2.2 x).2 ⟨by rw [← congrArg DiscreteSubfieldOver.E (hlev i)]; exact hx, hx1⟩) hRg hil y hi hl
    exact hasComponentModelsFromCharts_of_componentToBaseChange g ι hg f K G Mg γ hiso hs (t : Set X₀.affineOpens) hcov L₀ L hlev O' j hj hc h1B
      (fun i => (hfield i).1) (fun i => (hfield i).2) hLU
      (map_eq_closedPoint_of_mem_support_comap_iInf_baseChange g ι f h K G Mg γ hs L₀ L hlev O' j hj hc hRg)
      (fun i M x hx => isIntegrallyClosed_stalkSubalgebra_image j (isPullback_baseChangeMap f _ _ _ hc) Mg γ hj.1 hn hM i M x hx)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem existsNormalizedModels_of_subfieldForms (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (hess : EssFiniteTypeOfFG.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) (h0B : HasFormMonotoneOverSubfield.{u}) (hnl : FormOfNormalizationEqIntegralClosureOverSubfield.{u})
    (h4B : FormOfLocalizationEqOverSubfield.{u}) (hlo : ExistsPrimeLyingOverOverSubfield.{u}) : ExistsNormalizedModelsOfGenericComponents.{u} :=
  existsNormalizedModels_of_subfieldForms_of_existsCharts hex hdir hess h1B h0B hnl h4B hlo (existsChartsForComponentModels_of_fieldFormExistsOverSubfield hex hdir h1B)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
