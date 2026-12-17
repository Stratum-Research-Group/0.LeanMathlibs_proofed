import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.RationalRankUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.TranscendenceDegreeChart
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.ChartInverse
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.ChartInvariance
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

theorem trdeg_chart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : TranscendenceDegreeStable p w C :=
  fun _ _ _ _ _ _ _ hsh _ => trdeg_baseSubfield hsh

theorem residueField_trdeg_chart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    ResidueTranscendenceDegreeStable p w C :=
  fun _ _ _ _ _ _ _ hsh _ => residue_trdeg_baseSubfield hsh

theorem chart_invariant (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : ChartInverse p w C :=
  chart_invariant_of_valuation (residueField_trdeg_chart p w C) (trdeg_chart p w C)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
