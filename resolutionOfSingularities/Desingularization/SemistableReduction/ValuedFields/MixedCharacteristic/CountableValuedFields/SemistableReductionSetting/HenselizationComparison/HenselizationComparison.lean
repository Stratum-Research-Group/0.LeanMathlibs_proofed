import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ReductionToLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ReductionPolynomial
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.PolynomialReductionChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselLiftReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction hiding LocalUniformizationOfClearingDenominators LocalUniformizationOfInvariantEquality LocalUniformizationOfMonomialization IsReductionToLocalUniformization LocalUniformizationOfRefinement LocalUniformizationOfSeparableResidueField LocalUniformizationOfResidueTranscendenceDegree LocalUniformizationOfTranscendenceDegree PolynomialDecomposition exists_chart_at_center denseRange_valuation
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement

def henselizationComparison (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → ∃ θ' : Ω, IsSemistableShape w C x W θ' ∧ henselization w (grothendieckGroup C x W θ') = henselization w (grothendieckGroup C x W θ) ∧
      ∃ m : ℕ, reductionPolynomial w C W θ' m

def semistableReductionSettingComparison (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (m : ℕ),
    IsSemistableShape w C x W θ → reductionPolynomial w C W θ m → OrthogonalTheta w C x W θ ∧ IsOrthogonalTheta w C x W θ

theorem link_of_reduction {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    (hH : henselizationComparison p w C) (hO : semistableReductionSettingComparison p w C) : PolynomialReduction p w C := fun hp hS r s x W θ hsh => by
  obtain ⟨θ', hsh', hh, m, hm⟩ := hH hp hS r s x W θ hsh
  obtain ⟨ho, hP⟩ := hO hp hS r s x W θ' m hsh' hm
  exact ⟨θ', hsh', ho, hP, hh⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.HenselizationLink
