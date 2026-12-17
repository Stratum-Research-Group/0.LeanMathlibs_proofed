import Mathlib
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization

noncomputable def chartBaseMonomial {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (r : ℕ) (κ : Type) (π : C) (x : Fin r → L) (z : κ → L) : Subalgebra vC.integer L :=
  Algebra.adjoin vC.integer ({algebraMap C L π / ∏ i, x i} ∪ Set.range x ∪ Set.range z)

def IsNormalMonomialChart : Prop :=
  ∀ (C L : Type u) [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0) (r : ℕ) (κ : Type) (π : C)
    (x : Fin r → L) (z : κ → L), π ≠ 0 → vC π ≤ 1 → AlgebraicIndependent C (Sum.elim x z) →
    ∀ a ∈ chartBaseMonomial vC r κ π x z, ∀ b ∈ chartBaseMonomial vC r κ π x z, b ≠ 0 →
      IsIntegral (chartBaseMonomial vC r κ π x z) (a / b) → a / b ∈ chartBaseMonomial vC r κ π x z

def IsChartIndependent (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (S : MonomialChart w K), AlgebraicIndependent k S.parameter

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation
