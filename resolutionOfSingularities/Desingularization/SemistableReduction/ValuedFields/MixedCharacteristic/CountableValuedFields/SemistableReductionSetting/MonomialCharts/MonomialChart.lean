import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.CommonDenominator
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.MonomialDecomposition
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.Monomialization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
  (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)

def PolynomialDecomposition (p : ℕ) : Prop :=
  p.Prime → SemistableReductionSetting p w C → IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ →
    ∀ f ∈ Algebra.adjoin C (Set.range x ∪ Set.range W), f ≠ 0 → Decomposition w C x W θ f

end

theorem monomial_chart_of_valuation {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    (hP : ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), PolynomialDecomposition w C x W θ p) : Monomialization p w C := by
  intro hp hS r s x W θ hsh ho ψ hψ hψ0
  have hx : ∀ i, x i ≠ 0 := hsh.1.1
  have hE : ∀ c ∈ InitialDivisor C x W, c ≠ 0 → Decomposition w C x W θ c := by
    intro c hc hc0
    obtain ⟨f, hf, g, hg, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    have hg0 : g ≠ 0 := fun h0 => hc0 (by rw [h0, div_zero])
    have hf0 : f ≠ 0 := fun h0 => hc0 (by rw [h0, zero_div])
    rw [div_eq_mul_inv]
    exact (hP r s x W θ hp hS hsh ho f hf hf0).mul hx (hP r s x W θ hp hS hsh ho g hg hg0).inv
  exact (exists_decomposition_of_orthogonal ho hE hx ψ hψ hψ0).isUnit_eval

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
