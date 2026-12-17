import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.Shape
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

def rootValue (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x' : Fin r → Ω) (W : Fin s → Ω) (θ' : Ω),
    IsSemistableShape w C x' W θ' → ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ x'' : Fin r → Ω, (∀ i, x'' i ^ n = x' i) →
    ∀ b ∈ grothendieckGroup C x'' W θ', b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧
      w b = w (γ : Ω) * ∏ i, w (x'' i) ^ a i

def rootRingElement (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x' : Fin r → Ω) (W : Fin s → Ω) (θ' : Ω),
    IsSemistableShape w C x' W θ' → ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ x'' : Fin r → Ω, (∀ i, x'' i ^ n = x' i) →
    ∀ u ∈ grothendieckGroup C x'' W θ', w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C))
      (D : MvPolynomial (Fin s) C), (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧
      (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W D) = 1 ∧
      w (u - (Q.map (evalWeight C W)).eval θ' / evalWeight C W D) < 1

def primitiveElement (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x'' : Fin r → Ω) (W : Fin s → Ω) (θ0 : Ω),
    IsSemistableShape w C x'' W θ0 → ∀ F2 : IntermediateField C Ω, (F2 : Set Ω) = henselization w (grothendieckGroup C x'' W θ0) →
    ∀ T : Finset Ω, (∀ t ∈ T, rootInHenselization w F2 t) →
    ∃ θ'' : Ω, IsSemistableShape w C x'' W θ'' ∧ (∃ c ∈ grothendieckGroup C x'' W θ'', w (θ0 - c) < 1) ∧
      ∀ t ∈ T, ∃ c ∈ grothendieckGroup C x'' W θ'', w (t - c) < 1

theorem root_hasShape (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hv : rootValue p w C) (hr : rootRingElement p w C) (hp : p.Prime) (hS : LocalUniformizationSetting p w C) {r s : ℕ}
    {x' : Fin r → Ω} {W : Fin s → Ω} {θ' : Ω} (hsh : IsSemistableShape w C x' W θ') {n : ℕ} (hn0 : 0 < n)
    (hn : ¬ p ∣ n) (x'' : Fin r → Ω) (hx : ∀ i, x'' i ^ n = x' i) : IsSemistableShape w C x'' W θ' := by
  refine ⟨⟨fun i h => hsh.1.1 i (by rw [← hx i, h, zero_pow hn0.ne']), fun a γ hγ h => ?_⟩,
    hsh.2.1, hsh.2.2.1, hv hp hS r s x' W θ' hsh n hn0 hn x'' hx,
    hr hp hS r s x' W θ' hsh n hn0 hn x'' hx⟩
  have h2 : (∏ i, w (x'' i) ^ a i) ^ n = w ((γ ^ n : C) : Ω) := by
    rw [h, ← map_pow]; norm_cast
  rw [← Finset.prod_pow] at h2
  have h3 : ∀ i, (w (x'' i) ^ a i) ^ n = w (x' i) ^ a i := fun i => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (a i), zpow_mul, zpow_natCast, ← map_pow, hx i]
  simp_rw [h3] at h2
  exact hsh.1.2 a (γ ^ n) (pow_ne_zero _ hγ) h2

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
