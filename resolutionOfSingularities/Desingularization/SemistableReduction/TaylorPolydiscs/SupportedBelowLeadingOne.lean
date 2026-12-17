import Desingularization.SemistableReduction.TaylorPolydiscs.WeightedCoeffBound
import Mathlib.RingTheory.MvPowerSeries.Expand
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {σ : Type} {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

lemma coeff_pow_char_pow_eq_zero (a : ℕ) (g : MvPowerSeries σ R) (K : σ →₀ ℕ) (i : σ)
    (hi0 : 0 < K i) (hiq : K i < p ^ a) : coeff K (g ^ p ^ a) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_iterateFrobenius_expand p hp g a, coeff_map,
    coeff_expand_of_not_dvd (p ^ a) (pow_ne_zero a hp) g (i := i), map_zero]
  intro h
  exact absurd (Nat.le_of_dvd hi0 h) (not_le.2 hiq)

lemma coeff_mul_pow_char_pow (a : ℕ) (A g : MvPowerSeries σ R) (K : σ →₀ ℕ)
    (hK : ∀ m, K m < p ^ a) : coeff K (A * g ^ p ^ a) = coeff K A * constantCoeff g ^ p ^ a := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (K, 0)]
  · rw [coeff_zero_eq_constantCoeff_apply, map_pow]
  · rintro ⟨K1, K2⟩ hx hne
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h2 : K2 = 0
    · subst h2
      rw [add_zero] at hx'
      exact absurd (by rw [hx']) hne
    · obtain ⟨i, hi⟩ : ∃ i, K2 i ≠ 0 := by
        by_contra h
        push Not at h
        exact h2 (Finsupp.ext h)
      have hle : K2 i ≤ K i := by rw [← hx', Finsupp.add_apply]; omega
      rw [coeff_pow_char_pow_eq_zero p a g K2 i (Nat.pos_of_ne_zero hi) (lt_of_le_of_lt hle (hK i)),
        mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero K)) h

end

section
variable {σ : Type} {R : Type u} [CommRing R]

def SupportedBelowWithLeadingOne (g : MvPowerSeries σ R) (I : σ →₀ ℕ) : Prop :=
  (∀ K, coeff K g ≠ 0 → K ≤ I) ∧ coeff I g = 1

lemma supportedBelowWithLeadingOne_one : SupportedBelowWithLeadingOne (1 : MvPowerSeries σ R) 0 := by
  classical
  refine ⟨fun K hK => ?_, by simp⟩
  rw [coeff_one] at hK
  split_ifs at hK with h
  · rw [h]
  · exact absurd rfl hK

lemma SupportedBelowWithLeadingOne.mul {g h : MvPowerSeries σ R} {I I' : σ →₀ ℕ} (hg : SupportedBelowWithLeadingOne g I) (hh : SupportedBelowWithLeadingOne h I') :
    SupportedBelowWithLeadingOne (g * h) (I + I') := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [coeff_mul] at hK
    obtain ⟨⟨K1, K2⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
    have hx' : K1 + K2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [← hx']
    exact add_le_add (hg.1 K1 (left_ne_zero_of_mul hne)) (hh.1 K2 (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (I, I')]
    · rw [hg.2, hh.2, one_mul]
    · rintro ⟨K1, K2⟩ hx hne
      have hx' : K1 + K2 = I + I' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      by_contra h0
      have h1 := hg.1 K1 (left_ne_zero_of_mul h0)
      have h2 := hh.1 K2 (right_ne_zero_of_mul h0)
      apply hne
      have e1 : K1 = I := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      have e2 : K2 = I' := by
        ext i
        have a1 := h1 i
        have a2 := h2 i
        have a3 : K1 i + K2 i = I i + I' i := by
          rw [← Finsupp.add_apply, hx', Finsupp.add_apply]
        omega
      rw [e1, e2]
    · intro h
      simp at h

lemma SupportedBelowWithLeadingOne.pow {g : MvPowerSeries σ R} {I : σ →₀ ℕ} (hg : SupportedBelowWithLeadingOne g I) (n : ℕ) : SupportedBelowWithLeadingOne (g ^ n) (n • I) := by
  induction n with
  | zero => simpa using supportedBelowWithLeadingOne_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hg

lemma supportedBelowWithLeadingOne_C_add_X [Nontrivial R] (c : R) (m : σ) : SupportedBelowWithLeadingOne (C c + X m : MvPowerSeries σ R) (Finsupp.single m 1) := by
  classical
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [map_add, coeff_C, coeff_X] at hK
    by_cases h0 : K = 0
    · rw [h0]; exact zero_le
    · rw [if_neg h0, zero_add] at hK
      split_ifs at hK with h1
      · rw [h1]
      · exact absurd rfl hK
  · rw [map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), if_pos rfl,
      zero_add]

lemma supportedBelowWithLeadingOne_prod [Nontrivial R] (c : σ → R) (e : σ → ℕ) (s : Finset σ) :
    SupportedBelowWithLeadingOne (∏ m ∈ s, (C (c m) + X m : MvPowerSeries σ R) ^ e m)
      (∑ m ∈ s, e m • Finsupp.single m 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedBelowWithLeadingOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((supportedBelowWithLeadingOne_C_add_X (c a) a).pow (e a)).mul ih

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration
