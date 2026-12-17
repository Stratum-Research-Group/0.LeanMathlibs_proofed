import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupDescent
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.SchemeModels.ValuationCenters

theorem memOfMemNormalizedBlowupOfOneMem : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MemOfMemNormalizedBlowupOfOneMem.{u} := by
  intro kk _ _ Ks _ _ 𝒳 𝔍 hV hJ S hS h1
  have hS' := hS
  obtain ⟨S₀, hS₀, _, _, _, _, _, _, hd⟩ := hS'
  have h10 := h1 S₀ hS₀ hd
  have hpr : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt 𝔍 S₀ := by
    refine ⟨1, Set.Subset.antisymm (fun f hf => ?_) ?_⟩
    · exact Submodule.mem_span_singleton.2 ⟨⟨f, Desingularization.SemistableReduction.SchemeModels.ValuationCenters.idl_subset hV hJ hS₀ hf⟩, by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
    · rw [← Desingularization.SemistableReduction.SchemeModels.ValuationCenters.spanIn_idl_eq hV hJ hS₀]
      exact Submodule.span_mono (Set.singleton_subset_iff.2 h10)
  have hS₀W : S₀ ∈ Desingularization.LogRegularModels.normalizedBlowup 𝒳 𝔍 := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).of_princ hV hJ hS₀).2 hpr
  have hWvar := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var hV hJ).1
  have e : S = S₀ :=
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.eq_of_dominates_of_mem hWvar (Desingularization.SemistableReduction.SchemeModels.ValuationCenters.isLocalSubalgebra_of_mem hWvar hS) hS hS₀W (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl S) hd
  rw [e]
  exact hS₀

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
