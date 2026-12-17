import Foliation.Curves.GlobalStep.LcLocusClosed

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

theorem normalizedBlowupOfSingularIdealIsModel : NormalizedBlowupOfSingularIdealIsModel.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hs
  haveI := perfectBaseField_of_charZero' k
  have hN := ChartProperties.normalizedBlowupChartDescription k
  obtain ⟨hX, hIdl, -, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hs
  refine ⟨nonGoodLocusIdeal D (spaceOfAffineCharts AX), hIdl, fun R _ f hf => ⟨hf.1, 1, ?_⟩, rfl, fun R' hR' => ?_⟩
  · rw [pow_one]; exact Submodule.subset_span hf
  obtain ⟨g, hg⟩ := (hN.var hX hIdl).2.2.1 R' hR'
  refine ⟨g, ?_, hg⟩
  rintro rfl
  obtain ⟨R, hR, j, hj, hj0, -, -, -, hdom⟩ := hR'
  have hjp : j ∈ pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) R' :=
    Submodule.subset_span ⟨R, hR, hdom, hj⟩
  rw [hg] at hjp
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hjp
  exact hj0 (by rw [← ha, smul_zero])

end Foliation.Curves.GlobalStep
