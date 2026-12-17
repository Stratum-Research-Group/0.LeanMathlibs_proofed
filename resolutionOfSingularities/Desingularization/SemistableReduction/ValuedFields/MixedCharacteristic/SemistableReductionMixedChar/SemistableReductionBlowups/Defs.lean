import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SemistableReductionBlowups.Criterion
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.Basic
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup

variable {E K : Type u} [Field E] [Field K] [Algebra E K] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)

noncomputable abbrev semistableReductionBlowup (u : K) (c c' : E) : Subalgebra vE.integer K :=
  Algebra.adjoin vE.integer {u / algebraMap E K c, algebraMap E K c' / u}

def SemistableReductionExists (u : K) : Prop :=
  ∀ y : K, v y ≤ 1 → SemistableReductionCriterion vE (v u) fun c c' => c ≠ 0 → c' ≠ 0 → ∃ b ∈ semistableReductionBlowup vE u c c', v b = 1 ∧ y * b ∈ semistableReductionBlowup vE u c c'

def SemistableReductionExistsUniform : Prop :=
  ∀ (E K : Type u) [Field E] [Field K] [Algebra E K] [IsAlgClosed E] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)
    (_ : ∀ a : E, v (algebraMap E K a) = vE a) (t : K), (∃ ϖ : E, ϖ ≠ 0 ∧ vE ϖ < 1) → Transcendental E t → AffineLine.generator E t →
    ∀ α₀ : E, (∀ c : E, vE c ≠ v (t - algebraMap E K α₀)) → SemistableReductionExists vE v (t - algebraMap E K α₀)

def semistableReductionBundle : Prop := SemistableReductionExistsUniform.{u} → AffineLine.secondCaseLine.{u}

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
