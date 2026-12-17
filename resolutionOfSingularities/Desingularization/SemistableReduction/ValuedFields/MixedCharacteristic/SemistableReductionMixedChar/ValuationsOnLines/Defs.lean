import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.CenterCondition
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)

variable (E) in
def generator (t : K) : Prop := ∀ y : K, ∃ P Q : E[X], aeval t Q ≠ 0 ∧ y = aeval t P / aeval t Q

def FirstCase (t : K) : Prop := ∀ α : E, ∃ c : E, vE c = v (t - algebraMap E K α)

def SecondCase (t : K) : Prop := ∃ α₀ : E, ∀ c : E, vE c ≠ v (t - algebraMap E K α₀)

theorem residueField_transcendental_or_algebraic (t : K) : FirstCase vE v t ∨ SecondCase vE v t := by
  by_cases h : FirstCase vE v t
  · exact Or.inl h
  · unfold FirstCase at h
    push Not at h
    exact Or.inr h

def firstCaseData (h : ∀ a : E, v (algebraMap E K a) = vE a) : Prop :=
  letI := FormalSmoothness.integralAlgebra vE v h
  ∀ S : Finset v.integer, ∃ z : v.integer, Transcendental vE.integer z ∧ ∀ a ∈ S, a ∈ AlgClosedReduction.center (Algebra.adjoin vE.integer {z})

def secondCaseData (h : ∀ a : E, v (algebraMap E K a) = vE a) : Prop :=
  letI := FormalSmoothness.integralAlgebra vE v h
  ∀ S : Finset v.integer, ∃ (x y : v.integer) (γ : vE.integer), x * y = algebraMap vE.integer v.integer γ ∧
    algebraMap vE.integer v.integer γ ≠ 0 ∧ Transcendental vE.integer x ∧ ∀ a ∈ S, a ∈ AlgClosedReduction.center (Algebra.adjoin vE.integer {x, y})

end

def firstCaseLine : Prop :=
  ∀ (E K : Type u) [Field E] [Field K] [Algebra E K] [IsAlgClosed E] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)
    (h : ∀ a : E, v (algebraMap E K a) = vE a) (t : K), Transcendental E t → generator E t → FirstCase vE v t → firstCaseData vE v h

def secondCaseLine : Prop :=
  ∀ (E K : Type u) [Field E] [Field K] [Algebra E K] [IsAlgClosed E] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)
    (h : ∀ a : E, v (algebraMap E K a) = vE a) (t : K), (∃ ϖ : E, ϖ ≠ 0 ∧ vE ϖ < 1) → Transcendental E t → generator E t →
    SecondCase vE v t → secondCaseData vE v h

def firstCohomology : Prop :=
  ∀ (E K : Type u) [Field E] [Field K] [Algebra E K] [IsAlgClosed E] (vE : Valuation E ℝ≥0) (v : Valuation K ℝ≥0)
    (h : ∀ a : E, v (algebraMap E K a) = vE a) (t : K), (∃ ϖ : E, ϖ ≠ 0 ∧ vE ϖ < 1) → Transcendental E t → generator E t →
    letI := FormalSmoothness.integralAlgebra vE v h
    Subsingleton (Algebra.H1Cotangent vE.integer v.integer)

theorem firstCohomology_line_eq_zero_of (hR : AlgClosedReduction.BaseRing.{u}) (h1 : firstCaseLine.{u}) (h2 : secondCaseLine.{u}) : firstCohomology.{u} := by
  intro E K _ _ _ _ vE v h t hϖ ht hg
  letI := FormalSmoothness.integralAlgebra vE v h
  refine hR vE.integer v.integer fun S => ?_
  rcases residueField_transcendental_or_algebraic vE v t with hc | hc
  · exact Or.inl (h1 E K vE v h t ht hg hc S)
  · exact Or.inr (h2 E K vE v h t hϖ ht hg hc S)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine
