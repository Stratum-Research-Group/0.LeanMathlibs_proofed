import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def AbhyankarType (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∃ (x : Fin r → Ω) (W : Fin s → Ω) (θ0 : Ω)
      (P : Polynomial (MvPolynomial (Fin s) C)),
      (∀ i, x i ∈ L) ∧ (∀ l, W l ∈ L) ∧ θ0 ∈ L ∧
      ((∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0) ∧
      (∀ b ∈ L, b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧ w b = w (γ : Ω) * ∏ i, w (x i) ^ a i) ∧
      (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
        (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1) ∧
      w θ0 ≤ 1 ∧ (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
      w ((P.map (evalWeight C W)).eval θ0) < 1 ∧ w ((P.map (evalWeight C W)).derivative.eval θ0) = 1 ∧
      ∀ u ∈ L, w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
        (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
        w (evalWeight C W D) = 1 ∧ w (u - (Q.map (evalWeight C W)).eval θ0 / evalWeight C W D) < 1

def henselRoot (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (s : ℕ) (W : Fin s → Ω) (θ0 : Ω)
    (P : Polynomial (MvPolynomial (Fin s) C)) (L : IntermediateField C Ω),
    (∀ l, W l ∈ L) → θ0 ∈ L → (∀ l, w (W l) = 1) → w θ0 ≤ 1 →
    (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) → w ((P.map (evalWeight C W)).eval θ0) < 1 →
    w ((P.map (evalWeight C W)).derivative.eval θ0) = 1 →
    ∃ θ ∈ henselization w L, w (θ - θ0) < 1 ∧ (P.map (evalWeight C W)).eval θ = 0

def HenselianField (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ K : IntermediateField C Ω,
    ∃ F : IntermediateField C Ω, (F : Set Ω) = henselization w K

def HenselianTransfer (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ K L : IntermediateField C Ω,
    (K : Set Ω) ⊆ henselization w L → henselization w K ⊆ henselization w L

def algebraicHenselization (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∀ (x : Fin r → Ω) (W : Fin s → Ω), (∀ i, x i ∈ L) → (∀ l, W l ∈ L) →
    ((∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0) →
    (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1) →
    ∀ a ∈ henselization w L, IsAlgebraic (adjoin C (Set.range x ∪ Set.range W)) a

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
