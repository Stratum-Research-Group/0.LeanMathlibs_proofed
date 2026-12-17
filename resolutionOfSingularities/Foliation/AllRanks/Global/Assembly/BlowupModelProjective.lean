import Mathlib
import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements
import Foliation.Curves.GlobalStep.ModelComparisonConclusion

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Foliation.Compat.Algebra Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem normalizedBlowupModelIsCompleteNormal : NormalizedBlowupModelIsCompleteNormal.{u} := by
  intro k K _ _ _ _ _ sX AX π hX hs _ W' hW'
  obtain ⟨J, hJ, hcos, rfl, -⟩ := hW'
  have := perfectBaseField_of_charZero' k
  have hXv := isVariety_spaceOfAffineCharts hX hs
  have hvar := (ChartProperties.normalizedBlowupChartDescription k).var hXv hJ
  have hWv := hvar.1
  obtain ⟨s1, A1, hpos, hch, hA1⟩ := exists_chart_cover_of_isVariety hWv
  have hsp : spaceOfAffineCharts A1 = normalizedBlowup (spaceOfAffineCharts AX) J := Set.ext fun R => hA1 R
  obtain ⟨hc, hn, hd⟩ := isCompleteModel_of_modif_spaceOfAffineCharts hX hWv hvar.2.1 hpos hch hA1
  refine ⟨s1, A1, hsp, hc, hn, hd, ?_⟩
  have hopen : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  have hU : ∀ O : Subalgebra k K, O ∈ spaceOfAffineCharts AX → (1 : K) ∈ π O → O ∈ normalizedBlowup (spaceOfAffineCharts AX) J := by
    intro O hO h1
    obtain ⟨-, n, hn⟩ := hcos O hO h1
    rw [one_pow] at hn
    obtain ⟨hJO, hsp', -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hJ hO
    have h1J : (1 : K) ∈ J O := by rw [← hsp']; exact hn
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ hXv hJ hO).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxO : x ∈ O := hJO hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hxO⟩, by simp [Subalgebra.smul_def]⟩
    · rw [← hsp']; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1J)
  refine ⟨fun O hO h1 => (hA1 O).2 (hU O hO h1), fun O' O hO' hO h1 hdom => ?_⟩
  have hOW := hU O hO h1
  have hO'W := (hA1 O').1 hO'
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hO'W
  have hloc : IsLocalSubalgebra O' := ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  obtain ⟨V, hV, hVd⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hloc
  exact hWv.2 O' hO'W O hOW V hV hVd (Localizations.dominates_trans hVd (ringDominates_iff_dominates.1 hdom))

end Foliation.AllRanks.Global.Assembly
