import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ExtendIdealSheaf
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.RankOneBaseAxioms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace IdealSheafExtension

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isCosupportedIn_extendIdealSheaf {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X (extendIdealSheaf L 𝔍) (groundConstantIdealOnBase g K) := by
  intro R hR x hx
  obtain ⟨c, hcR, rfl⟩ := (LevelIdeal.mem_span_singleton_iff_exists_mul R _ x).1 hx
  obtain ⟨n, hn⟩ := exists_uniformizerForm_pow_mem s h𝔍 hc (s.sub R hR)
  obtain ⟨y, -, hy1, hy⟩ := L.unif g.π (L.le g.uniformizer_mem_discreteSubfield) g.π_lt
  refine ⟨R.mul_mem hcR (LevelIdeal.uniformizer_mem R), n, ?_⟩
  show _ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (L.incl '' 𝔍 (L.restrictSubalgebra R)))
  rw [LevelIdeal.span_idem]
  have e : (c * algebraMap g.Eb K g.π) ^ n
      = (c ^ n * algebraMap g.Eb K y ^ n) * L.incl (L.uniformizerForm ^ n) := by
    rw [map_pow, FunctionFieldFormOver.inclusion_uniformizerForm, hy, map_mul]; ring
  rw [e]
  exact LevelIdeal.smul_mem_span (R.mul_mem (R.pow_mem hcR n) (R.pow_mem (LevelIdeal.algebraMap_mem_of_valuation_le_one R y hy1) n))
    (Submodule.subset_span ⟨_, hn, rfl⟩)

theorem isIdealDefinedOverForm_extendIdealSheaf_and_restrict_eq {L : FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal) {R : Subalgebra g.vE.integer K} (hR : R ∈ X) :
    IsIdealDefinedOverForm L R (extendIdealSheaf L 𝔍 R) ∧ 𝔍 (L.restrictSubalgebra R) = L.restrictSet (extendIdealSheaf L 𝔍 R) := by
  refine ⟨subset_antisymm ?_ ?_, ?_⟩
  · show (Submodule.span R (L.incl '' 𝔍 (L.restrictSubalgebra R)) : Set K) ⊆
      (Submodule.span R (L.incl '' (L.incl ⁻¹' (Submodule.span R (L.incl '' 𝔍 (L.restrictSubalgebra R)) : Set K))) : Set K)
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_mono (Set.image_mono fun t ht => ?_)
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  · show (Submodule.span R (L.incl '' (L.incl ⁻¹' (Submodule.span R (L.incl '' 𝔍 (L.restrictSubalgebra R)) : Set K))) : Set K) ⊆
      (Submodule.span R (L.incl '' 𝔍 (L.restrictSubalgebra R)) : Set K)
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    exact Set.image_preimage_subset _ _
  · by_cases hv : IsVertical g R
    · exact (formOfExtendedSubmoduleEq_of_integersSplit integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L R (Or.inr ⟨hv, s.isPointDefinedOverForm_of_isVertical R hR hv⟩) (𝔍 (L.restrictSubalgebra R))
        (span_apply_eq_and_apply_subset s h𝔍 (s.sub R hR)).1).symm
    · have h1 : 𝔍 (L.restrictSubalgebra R) = (L.restrictSubalgebra R : Set L.FormField) :=
        apply_eq_self_of_isUnitIn_uniformizerForm s h𝔍 hc (s.sub R hR) (LevelIdeal.isUnitIn_uniformizerForm_of_not_isVertical L hv)
      show _ = L.restrictSet (L.extendIdeal R (𝔍 (L.restrictSubalgebra R)))
      rw [h1]
      apply subset_antisymm
      · intro x hx
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      · intro x hx
        exact LevelIdeal.span_subset_subalgebra_of_subset (T := L.incl '' (L.restrictSubalgebra R : Set L.FormField)) (by rintro _ ⟨t, ht, rfl⟩; exact ht) hx

end IdealSheafExtension

theorem existsIdealOfIdealForm : ExistsIdealOfIdealForm.{u} := by
  intro kk _ _ g K _ _ L X s 𝔍 _ h𝔍 hc
  refine ⟨IdealSheafExtension.extendIdealSheaf L 𝔍, IdealSheafExtension.isCoherentIdealSheaf_extendIdealSheaf (NormalizedBlowupCharts.specLocalization_rankOneBase g) s h𝔍, IdealSheafExtension.isCosupportedIn_extendIdealSheaf s h𝔍 hc,
    ⟨fun R hR => IdealSheafExtension.isIdealDefinedOverForm_extendIdealSheaf_and_restrict_eq s h𝔍 hc hR, fun S hS hU => ?_⟩, fun _ _ => rfl⟩
  rw [IdealSheafExtension.apply_eq_self_of_isUnitIn_uniformizerForm s h𝔍 hc hS hU]
  exact S.one_mem

end Desingularization.SemistableReduction.LevelIdeals
