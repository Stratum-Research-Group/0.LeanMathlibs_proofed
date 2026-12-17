import Desingularization.SemistableReduction.LevelModels.SpreadingOut.ValuedGround
open Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelSubrings

theorem ValuedGround.infinite_baseField {kk : Type u} [Field kk] (g : ValuedGround kk) : Infinite kk := by
  classical
  by_contra hinf
  haveI : Finite kk := not_infinite_iff_finite.1 hinf
  haveI : Fintype kk := Fintype.ofFinite kk
  haveI : IsAlgClosed g.Eb := g.ground.1
  have hq : 1 < Fintype.card kk := Fintype.one_lt_card
  have hcard : ∀ c : kk, c ^ Fintype.card kk = c := FiniteField.pow_card
  generalize Fintype.card kk = q at hq hcard
  have hdeg : (X ^ q - (X + 1) : g.Eb[X]).degree ≠ 0 := by
    have h1 : (X + 1 : g.Eb[X]).degree < (X ^ q : g.Eb[X]).degree := by
      rw [degree_X_pow, show (X + 1 : g.Eb[X]) = X + C 1 by simp, degree_X_add_C]
      exact_mod_cast hq
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hx' : x ^ q = x + 1 := by
    have : x ^ q - (x + 1) = 0 := by simpa [IsRoot.def] using hx
    exact sub_eq_zero.1 this
  have hx1 : g.vE x ≤ 1 := by
    by_contra h
    have h1 : 1 < g.vE x := not_le.1 h
    have h2 : g.vE (x ^ q) ≤ g.vE x := by
      rw [hx']
      exact g.vE.map_add_le le_rfl (by rw [map_one]; exact h1.le)
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (lt_self_pow₀ h1 hq))
  obtain ⟨c, hc⟩ := g.res x hx1
  have hpow : ∀ n : ℕ, g.vE (x ^ n - algebraMap kk g.Eb c ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : x ^ (n + 1) - algebraMap kk g.Eb c ^ (n + 1) =
          x ^ n * (x - algebraMap kk g.Eb c)
            + (x ^ n - algebraMap kk g.Eb c ^ n) * algebraMap kk g.Eb c := by ring
      rw [e]
      refine g.vE.map_add_lt ?_ ?_
      · rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hx1 n)) hc
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (g.valuation_algebraMap_le_one c)) ih
  have hcq : algebraMap kk g.Eb c ^ q = algebraMap kk g.Eb c := by
    rw [← map_pow, hcard]
  have h3 := g.vE.map_sub_lt (hpow q) hc
  have e : (x ^ q - algebraMap kk g.Eb c ^ q) - (x - algebraMap kk g.Eb c) = 1 := by
    rw [hx', hcq]
    ring
  rw [e, map_one] at h3
  exact lt_irrefl _ h3

end Desingularization.SemistableReduction.LevelSubrings
