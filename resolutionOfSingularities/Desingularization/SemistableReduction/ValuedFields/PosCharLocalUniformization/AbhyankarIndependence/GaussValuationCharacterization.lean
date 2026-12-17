import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValuationBasis
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def IsGaussValuation (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x0 : Fin r → Ω) (W0 : Fin s → Ω),
    ((∀ i, x0 i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x0 i) ^ a i = w (γ : Ω) → a = 0) →
    (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W0 Q) = 1) →
    ∀ e ∈ adjoin C (Set.range x0 ∪ Set.range W0), e ≠ 0 →
      ∃ (γ : C) (α : Fin r → ℤ), γ ≠ 0 ∧ w e = w (γ : Ω) * ∏ i, w (x0 i) ^ α i

def FiniteOver (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∀ (x0 : Fin r → Ω) (W0 : Fin s → Ω), (∀ i, x0 i ∈ L) → (∀ l, W0 l ∈ L) →
    ((∀ i, x0 i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x0 i) ^ a i = w (γ : Ω) → a = 0) →
    (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W0 Q) = 1) →
    ∃ D : ℕ, ∀ b ∈ L, ∃ (e : ℕ → Ω) (n : ℕ), (∀ i, e i ∈ adjoin C (Set.range x0 ∪ Set.range W0)) ∧
      0 < n ∧ n ≤ D ∧ e n = 1 ∧ ∑ i ∈ Finset.range (n + 1), e i * b ^ i = 0

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
