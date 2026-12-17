import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_add_bound_at_zero (p : ℕ) [Fact p.Prime] (ϑ : ℝ≥0) (hϑ : ϑ < 1) : IsAffineThreeReducible k Ω w p ϑ := by
  intro E U c a j hAD b hb
  obtain ⟨haE, hcE, hadm, hlt, hleast⟩ := hAD
  have hp : p.Prime := Fact.out
  set ρ := LocalUniformization.dist w U E with hρ
  have hcR : ρ ≤ w (U - c) := dist_root_le w E U c hcE
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, pow_one] at hlt
    have : U - c - a = U - (c + a) := by ring
    rw [this] at hlt
    exact absurd (dist_root_le w E U _ (E.add_mem hcE haE)) (not_le.2 hlt)
  by_contra hcon
  push Not at hcon
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hA := hadm hj
  set R := w (U - c) with hR
  set q := p ^ (i + 1) with hq
  have hqq : q = p ^ i * p := pow_succ p i
  have hρq : ρ ^ q ≤ R ^ q := pow_le_pow_left₀ zero_le hcR q
  have hwa : w a = R ^ q := by
    have e : a = (U - c) ^ q - ((U - c) ^ q - a) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [map_pow]; exact hlt.trans_le hρq), map_pow]
  have hwb : w b ^ p = R ^ q := by
    have e : b ^ p = a - (a - b ^ p) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [hwa]; exact hcon.trans_le hρq), hwa]
  set X := (U - c) ^ p ^ i with hX
  have hwX : w X = R ^ p ^ i := by rw [hX, map_pow]
  have hwb' : w b = R ^ p ^ i := by
    refine (pow_left_inj₀ zero_le zero_le hp.ne_zero).1 ?_
    rw [hwb, hqq, pow_mul]
  have hXp : X ^ p = (U - c) ^ q := by rw [hX, ← pow_mul, ← hqq]
  have h1 := valuation_sub_pow_sub_le w hp X b (j := 1) one_pos hwX.le hwb'.le
  rw [pow_one, ← pow_mul, ← pow_mul, ← hqq] at h1
  have hpR : w (p : Ω) * R ^ q < ρ ^ q :=
    hA.2.trans_le (mul_le_of_le_one_left zero_le hϑ.le)
  have h2 : w ((X - b) ^ p) < ρ ^ q := by
    have e : (X - b) ^ p = ((X - b) ^ p - ((U - c) ^ q - b ^ p)) + (((U - c) ^ q - a) + (a - b ^ p)) := by
      ring
    rw [e]
    exact (w.map_add _ _).trans_lt (max_lt (h1.trans_lt hpR) ((w.map_add _ _).trans_lt (max_lt hlt hcon)))
  have h3 : w (X - b) < ρ ^ p ^ i := by
    rw [map_pow, hqq, pow_mul] at h2
    exact lt_of_pow_lt_pow_left₀ p zero_le h2
  exact absurd (hleast i (Nat.lt_succ_self i) c (bound_mono w hp (Nat.le_succ i) hcR hA) b hb) (not_le.2 h3)

theorem valuation_add_bound_forall : AllAffineThreeReducible.{u} := fun p _ _ _ _ _ _ _ _ w _ _ _ ϑ _ hϑ => valuation_add_bound_at_zero w p ϑ hϑ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
