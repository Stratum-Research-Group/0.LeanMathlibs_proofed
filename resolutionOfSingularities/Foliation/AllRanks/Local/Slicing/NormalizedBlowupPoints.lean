import Foliation.AllRanks.Local.Slicing.ValuationPointOfChart
import Foliation.Compat.Algebra.ValuativeBlowupProperties

universe u

namespace Foliation.AllRanks.Local.Slicing

open Desingularization.LogRegularModels Compat.Torification

theorem exists_chart_localizationAt_of_mem_nbl {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (AK : Subalgebra k K)
    (J : IdealSheaf k K) (y : Subalgebra k K) (hA : IsAffineChart AK) (hJ : IsCoherentIdeal (spec AK) J) (hy : y ∈ normalizedBlowup (spec AK) J) :
    ∃ A1 : Subalgebra k K, AK ≤ A1 ∧ IsAffineChart A1 ∧ ∃ P : Ideal A1, P.IsPrime ∧ y = localizationAt A1 P := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨S, hSfin, -, -, hJS⟩ := hJ AK hA le_rfl
  have hAy : AK ≤ y := by
    obtain ⟨R₀, hR₀, j, -, -, N, -, -, hd₀⟩ := hy
    exact ((hb.spec_iff.1 hR₀).2.1).trans hd₀.1
  obtain ⟨s, -, -, hys⟩ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.exists_mem_spec_normalizedBlowupChart hb (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).spec_var hA) le_rfl hJS hy hAy
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart AK S s, Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalizedBlowupChart AK S s,
    (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isAffineChart_normalizedBlowupChart_and_isInvariant (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) hA hSfin).1, ?_⟩
  obtain ⟨P, hP, rfl⟩ := hys
  exact ⟨P, hP, rfl⟩

end Foliation.AllRanks.Local.Slicing
