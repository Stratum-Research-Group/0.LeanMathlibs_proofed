import Desingularization.SemistableReduction.ValuedFields.Charts.StandardChartDefs
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.Charts.PrestandardChart
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.ReductionPrinciples
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardModelRefinement
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.PrestandardChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartMinpoly
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.IntegrallyClosedChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.GaussValuationCharts.AlgebraicIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.StandardForm
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem coeff_zero_eq {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω} (C : MonomialChart w K) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization.baseAlgebra C = C.base := by
  unfold Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization.baseAlgebra MonomialChart.base
  congr 1
  ext f
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_range, MonomialChart.parameter, Sum.exists,
    Sum.elim_inl, Sum.elim_inr, or_assoc]

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.StandardForm

namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.StandardForm

theorem exists_standardChart_of_separable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hP : IsPrestandardChart k Ω w) :
    IsStandardChart k Ω w := by
  have hI : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.IsChartIndependent k Ω w := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.algebraicIndependent_of (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart.chart_isPrestandard k Ω w)
  intro K C
  obtain ⟨θ, G, ⟨hGm, hGc, hG0, hG1, hR⟩, hker⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart.minpoly_chart k Ω w K C
    (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.isIntegrallyClosed_chart hI K C) (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart.chart_isPrestandard k Ω w K C)
  rw [coeff_zero_eq] at hGc hR hker
  refine ⟨hI K C, θ, G, hGm, hGc, hker, hG0, hG1, SetLike.coe_injective ?_⟩
  rw [hR]; rfl

theorem exists_standardChart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hP : IsPrestandardChart k Ω w) :
    Desingularization.SemistableReduction.RegularModels.LocalUniformization.StandardForm k Ω w := by
  intro K C
  obtain ⟨hind, θ, G, hGm, hGc, hker, hG0, hG1, hR⟩ := exists_standardChart_of_separable hw hP K C
  exact ⟨hind, θ, G, hGm, hGc, hG0, hG1, hker, by rw [hR]; rfl⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
