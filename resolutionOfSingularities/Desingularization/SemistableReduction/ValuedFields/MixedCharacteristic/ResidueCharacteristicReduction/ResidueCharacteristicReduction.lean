import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ResidueCharacteristic

theorem charZero_or_charP {C : Type u} [Field C] (vC : Valuation C ℝ≥0) (p : ℕ) (hp : p.Prime)
    (h : vC (p : C) < 1) : CharZero C ∨ CharP C p := by
  obtain ⟨q, hq⟩ := CharP.exists C
  rcases CharP.char_is_prime_or_zero C q with hq' | rfl
  · right
    by_cases hpq : p = q
    · subst hpq; exact hq
    · exfalso
      have hco : IsCoprime (p : ℤ) (q : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq').mpr hpq)
      obtain ⟨a, b, hab⟩ := hco
      have h1 : (a : C) * (p : C) = 1 := by
        have := congrArg (Int.cast : ℤ → C) hab
        push_cast at this
        rw [CharP.cast_eq_zero C q, mul_zero, add_zero] at this
        exact this
      have ha : vC (a : C) ≤ 1 := by
        have : (a : C) = ((a : vC.integer) : C) := by push_cast; rfl
        rw [this]; exact (a : vC.integer).2
      have h2 : vC ((a : C) * (p : C)) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) h
      rw [h1, map_one] at h2
      exact lt_irrefl _ h2
  · left; exact CharP.charP_to_charZero C

theorem localUniformizationMonomialDenominatorsResidueChar_of_posChar_of_mixedChar : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsMixedChar.{u} → Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} := by
  intro hE hM p _ C _ vC hG hp L _ _ v hv
  rcases charZero_or_charP vC p (Fact.out) hp with h0 | hc
  · exact hM p C vC hG hp L v hv
  · exact hE p C vC hG L v hv

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ResidueCharacteristic
