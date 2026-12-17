import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.HenselianField
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def torsionPart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∀ x0 : Fin r → Ω, (∀ i, x0 i ∈ L) →
    ((∀ i, x0 i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x0 i) ^ a i = w (γ : Ω) → a = 0) →
    ∃ D : ℕ, ∀ b ∈ L, b ≠ 0 → ∃ j : ℕ, 0 < j ∧ j ≤ D ∧ ∃ (γ : C) (α : Fin r → ℤ), γ ≠ 0 ∧
      w b ^ j = w (γ : Ω) * ∏ i, w (x0 i) ^ α i

def valuationBasis (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r : ℕ) (x0 : Fin r → Ω) (D : ℕ),
    (∀ i, x0 i ∈ L) →
    ((∀ i, x0 i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x0 i) ^ a i = w (γ : Ω) → a = 0) →
    (∀ b ∈ L, b ≠ 0 → ∃ j : ℕ, 0 < j ∧ j ≤ D ∧ ∃ (γ : C) (α : Fin r → ℤ), γ ≠ 0 ∧
      w b ^ j = w (γ : Ω) * ∏ i, w (x0 i) ^ α i) →
    ∃ x : Fin r → Ω, (∀ i, x i ∈ L) ∧
      ((∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0) ∧
      ∀ b ∈ L, b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧ w b = w (γ : Ω) * ∏ i, w (x i) ^ a i

def residualPart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∃ (W : Fin s → Ω) (θ0 : Ω) (P : Polynomial (MvPolynomial (Fin s) C)),
      (∀ l, W l ∈ L) ∧ θ0 ∈ L ∧
      (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
        (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1) ∧
      w θ0 ≤ 1 ∧ (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
      w ((P.map (evalWeight C W)).eval θ0) < 1 ∧ w ((P.map (evalWeight C W)).derivative.eval θ0) = 1 ∧
      ∀ u ∈ L, w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
        (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
        w (evalWeight C W D) = 1 ∧ w (u - (Q.map (evalWeight C W)).eval θ0 / evalWeight C W D) < 1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
