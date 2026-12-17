import Mathlib

namespace Desingularization.SemistableReduction.GermFamilies.GaussNormRadius

noncomputable def coeffGaussNorm (c : ℕ → ℝ) (r : ℝ) : ℝ := ⨆ n, c n * r ^ n

def GaussSupThresholdProperties : Prop := ∀ (c : ℕ → ℝ) (ν : ℕ), 1 ≤ ν → (∀ n, 0 ≤ c n ∧ c n ≤ 1) → 0 < c 0 → (∃ n ≤ ν, c n = 1) →
  let Γ := sSup {t | ∃ n < ν, t = c n ^ ((1:ℝ) / (ν - n : ℕ))}
  0 < Γ ∧ Γ ≤ 1 ∧ coeffGaussNorm c Γ = Γ ^ ν ∧ (∃ n < ν, c n * Γ ^ n = Γ ^ ν) ∧ (Γ < 1 → c ν = 1) ∧
    ∀ r, 0 < r → r ≤ 1 → (coeffGaussNorm c r ≤ r ^ ν ↔ Γ ≤ r)

end Desingularization.SemistableReduction.GermFamilies.GaussNormRadius
