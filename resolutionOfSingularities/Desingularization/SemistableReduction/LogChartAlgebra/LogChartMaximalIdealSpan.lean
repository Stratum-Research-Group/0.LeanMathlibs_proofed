import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.AwaySubalgebraSpan
import Desingularization.SemistableReduction.LogChartAlgebra.NonUnitsSpanOfEtaleInclusion
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem logChartMaximalIdealSpan_of_subalgebraSpectrumProperties (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.LogChartMaximalIdealSpan k := by
  intro K _ _ π A r c d e Q y W a₀ hLC p hp s g hg hgen
  obtain ⟨hA, -, -, -, ⟨hPA, hEt⟩, hLI, -⟩ := hLC
  have hR : Desingularization.LogRegularModels.localizationAt A p ∈ Desingularization.LogRegularModels.spec A := ⟨p, hp, rfl⟩
  have hloc : Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A p) (Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p)) = Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A p) :=
    hB.nonU_add (hB.pt ⟨A, hA, hR⟩).1
  have hPR : monomialSubalgebra (k := k) e Q y W ≤ Desingularization.LogRegularModels.localizationAt A p := hPA.trans (EtaleLogCharts.le_of_mem_spec hB hR)
  have hL : LinearIndependent k (FaceProjection.monomialFamily e Q y W) := hLI
  apply Set.Subset.antisymm
  · intro x hx
    have h1 := MonomialSpans.nonU_subset_spanIn_of_isEtaleInclusion hB hPA hEt hA hR hx
    simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at h1 ⊢
    refine (Submodule.span_le.2 ?_) h1
    rintro z ⟨hzP, hzN⟩
    exact MonomialSpans.mem_spanIn_nonUnits_monomials_of_mem_nonUnits hL hPR hloc g hg hgen hzP hzN
  · intro x hx
    rw [← hloc]
    refine MonomialSpans.spanIn_mono ?_ hx
    rintro z (⟨a, ha, hna, rfl⟩ | ⟨-, hzN⟩)
    · exact ⟨hPR (FaceProjection.laurentMonomial_mem_monomialSubalgebra k e Q y W ha), hna⟩
    · exact hzN

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
