import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ReductionPolynomial
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ResidueFieldExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidue
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.OrthogonalReduction
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.HenselizationComparison.HenselizationComparison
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

theorem chart_order_reduction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : HenselizationLink.semistableReductionSettingComparison p w C := by
  intro _ _ r s x W θ m hsh ⟨hm, ⟨P, hdeg, hLC, hroot⟩, hI⟩
  have horth := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction.orthogonal_of (x := x) hsh hI
  exact ⟨⟨m, horth, span_eq_of hm P hdeg hLC hroot⟩, ⟨m, hm, horth, P, hdeg, hLC, hroot⟩⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
