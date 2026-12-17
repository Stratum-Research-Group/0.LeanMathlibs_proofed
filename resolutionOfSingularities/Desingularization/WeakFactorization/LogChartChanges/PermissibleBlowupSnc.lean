import Desingularization.WeakFactorization.LogChartChanges.AfterCoordinateBlowup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.SemistableReduction.Cubes
universe u

theorem snc_normalizedBlowup_of_permissible (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.WeakFactorization.MonomialTowers.PermissibleBlowup k := by
  intro K _ _ X π C hX hC
  have hC0 := hC
  obtain ⟨⟨hCc, hCsub⟩, hCchart⟩ := hC
  have hB : SubalgebraSpectrumProperties k := subalgebraSpectrumProperties k
  have hG : GradingProperties k := gradingProperties_of_subalgebraSpectrumProperties k hB
  have hV : NormalVarietyProperties k := normalVarietyProperties_of_gradingProperties k hB hG
  have hI : CoherentIdealProperties k := coherentIdealProperties_of_normalVarietyProperties hB hG hV
  have hXv := hX.is_variety
  have hπc := hX.is_ideal
  have hrefl : ∀ R : Subalgebra k K, _root_.Desingularization.LogRegularModels.Dominates R R := fun R => by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨le_rfl, subset_rfl⟩
  obtain ⟨hYv, hprop, hprinC, -⟩ := NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup hB hV hI
    (normalizationFinite k) (ChartProperties.normalizationInvariant k) hG hXv hCc
  obtain ⟨hlies, -⟩ := hprop
  have hMc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (mulIdeal π C) := (hI.ops hπc hCc).1
  have hiso : ∀ R ∈ X, (1 : K) ∈ C R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C ∧
      ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C,
        _root_.Desingularization.LogRegularModels.Dominates R' R → R' = R := by
    intro R hR h1
    have hmem : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C := by
      rw [NormalizedBlowupChartDescription.mem_normalizedBlowup_iff_isPrincipalAt hB hV hI hXv hCc hR]
      show ∃ g, C R = _root_.Desingularization.LogRegularModels.spanIn R {g}
      refine ⟨1, ?_⟩
      ext x
      simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
      constructor
      · intro hx
        exact ⟨⟨x, (hCsub R hR).1 hx⟩, by simp [Subalgebra.smul_def]⟩
      · rintro ⟨a, rfl⟩
        have := ClosureExtensionProperties.mul_mem_ideal hV hXv hCc hR a.2 h1
        simpa [Subalgebra.smul_def] using this
    refine ⟨hmem, fun R' hR' hd => ?_⟩
    have hloc := NormalizedBlowupModelProperties.isLocalSubalgebra_of_mem_variety hB hYv hR'
    exact LogCharts.NormalizedBlowupCharts.eq_of_dominates_of_mem_variety hB hYv hR' hmem hloc (hrefl R') hd
  refine ⟨⟨hYv, ?_, ?_, ?_⟩, hiso⟩
  · exact (hI.pull_idl hXv (IdealSheaves.isOpenSubspace_self hV hYv) hlies hMc).1
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := hlies R' hR'
    have hloc := NormalizedBlowupModelProperties.isLocalSubalgebra_of_mem_variety hB hYv hR'
    have hXX : LiesOver X X := by
      intro R₀ hR₀
      exact ⟨R₀, hR₀, hrefl R₀⟩
    have hpπ : IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X π) R' := by
      refine NormalizedBlowupProperties.isPrincipalAt_pull_of_dominates hB hV hI hXv hXv hXX hR hloc hd ?_
      obtain ⟨g, hg⟩ := hX.principal R hR
      exact ⟨g, (hI.pull_self hXv hπc hR).trans hg⟩
    obtain ⟨g, hg⟩ := NormalizedBlowupProperties.isPrincipalAt_mulIdeal hpπ (hprinC R' hR')
    exact ⟨g, (hI.pull_ops hXv hloc ⟨R, hR, hd⟩).1.trans hg⟩
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := hlies R' hR'
    by_cases h1 : (1 : K) ∈ C R
    · rw [(hiso R hR h1).2 R' hR' hd]
      have hπR := hI.at_pt (IdealSheaves.isOpenSubspace_self hV hXv) hπc hR
      have heq : _root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C) R = π R := by
        rw [hI.pull_self hXv hMc hR]
        simp only [mulIdeal]
        apply Set.Subset.antisymm
        · intro x hx
          rw [← hπR.2.1]
          refine Submodule.span_mono ?_ hx
          rintro f ⟨a, ha, b, hb, rfl⟩
          rw [mul_comm]
          exact ClosureExtensionProperties.mul_mem_ideal hV hXv hπc hR ((hCsub R hR).1 hb) ha
        · intro x hx
          exact Submodule.subset_span ⟨x, hx, 1, h1, (mul_one x).symm⟩
      have hs := hX.snc R hR
      unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hs ⊢
      rw [heq]
      exact hs
    · obtain ⟨Cd, hQ, S, T, hCR⟩ := hCchart R hR h1
      have hne : (↑S : Set (Fin Cd.r)).Nonempty ∨ (↑T : Set (Fin Cd.c)).Nonempty := by
        by_contra hcon
        push Not at hcon
        obtain ⟨hS, hT⟩ := hcon
        obtain ⟨-, -, T0, -, ⟨f, hfT, hf0⟩, hT0⟩ := hI.at_pt (IdealSheaves.isOpenSubspace_self hV hXv) hCc hR
        have hf : f ∈ C R := by
          rw [hT0]
          exact Submodule.subset_span hfT
        rw [hCR, hS, hT] at hf
        exact hf0 (by simpa [_root_.Desingularization.LogRegularModels.spanIn] using hf)
      obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hsnc, -⟩ :=
        exists_log_coordinates_after_coordinate_blowup k K X π C R R' Cd S T hX hC0 hR hQ hne hCR hR' hd
      unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
      exact ⟨Cd', hsnc⟩

end Desingularization.WeakFactorization.LogChartChanges
