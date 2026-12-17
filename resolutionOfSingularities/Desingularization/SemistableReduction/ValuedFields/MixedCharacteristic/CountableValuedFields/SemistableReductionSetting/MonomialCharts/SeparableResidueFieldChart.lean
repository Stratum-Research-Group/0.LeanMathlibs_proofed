import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidueChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.SeparableResidueExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidue
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.ChartInverse
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic hiding LocalUniformizationSetting
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction

theorem residueField_separable_chart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : SeparableResidueFieldExtension p w C := by
  intro _ _ r s x W θ hsh _ π x' hadm f hf
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hf1 : w (g / h) ≤ 1 := by
    rw [map_div₀, hh1, div_one]
    exact valuation_le_one_of_mem_chartRing hsh hadm hg
  have hfK := div_mem (chartRing_le_baseSubfield hadm hg) (chartRing_le_baseSubfield hadm hh)
  by_cases hlt : w (g / h) < 1
  · refine ⟨Polynomial.X, ?_, ?_⟩
    · rw [Polynomial.map_X, Polynomial.eval_X]
      exact hlt
    · rw [Polynomial.map_X, Polynomial.derivative_X, Polynomial.eval_one, map_one]
  · exact isUnit_of_residue_separable hsh hfK (le_antisymm hf1 (not_lt.1 hlt))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
