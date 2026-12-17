import Mathlib

open scoped NNReal
namespace Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure

variable {A Eb : Type*} [CommRing A] [IsDomain A] [Field Eb] (v : Valuation Eb ℝ≥0) (E : Subfield Eb) (j : A →+* Eb)

theorem isUnit_of_valuation_eq_one (hj : Function.Injective j) (him : ∀ x, (∃ y, j y = x) ↔ (x ∈ E ∧ v x ≤ 1))
    {a : A} (ha : v (j a) = 1) : IsUnit a := by
  have hE := ((him (j a)).1 ⟨a, rfl⟩).1
  obtain ⟨b, hb⟩ := (him (j a)⁻¹).2 ⟨E.inv_mem hE, by rw [map_inv₀, ha, inv_one]⟩
  have h0 : j a ≠ 0 := fun h => by rw [h, map_zero] at ha; exact zero_ne_one ha
  exact IsUnit.of_mul_eq_one b (hj (by rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]))

theorem valuation_eq_one_of_isUnit (him : ∀ x, (∃ y, j y = x) ↔ (x ∈ E ∧ v x ≤ 1)) {a : A} (ha : IsUnit a) : v (j a) = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : v (j u) * v (j ↑u⁻¹) = 1 := by rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm ((him _).1 ⟨_, rfl⟩).2 ?_
  by_contra hlt
  push Not at hlt
  exact absurd h1 (ne_of_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt ((him _).1 ⟨_, rfl⟩).2))

theorem isDiscreteValuationRing_of_uniformizer (hj : Function.Injective j) (him : ∀ x, (∃ y, j y = x) ↔ (x ∈ E ∧ v x ≤ 1))
    (ϖ : Eb) (hϖE : ϖ ∈ E) (h0 : ϖ ≠ 0) (hlt : v ϖ < 1)
    (unif : ∀ x ∈ E, v x < 1 → ∃ y ∈ E, v y ≤ 1 ∧ x = ϖ * y) : IsDiscreteValuationRing A := by
  obtain ⟨p, hp⟩ := (him ϖ).2 ⟨hϖE, hlt.le⟩
  have hdiv : ∀ a : A, ¬ IsUnit a → ∃ a', a = p * a' := by
    intro a ha
    have hle := (him (j a)).1 ⟨a, rfl⟩
    have hl : v (j a) < 1 := lt_of_le_of_ne hle.2 fun h => ha (isUnit_of_valuation_eq_one v E j hj him h)
    obtain ⟨y, hyE, hy1, hy⟩ := unif _ hle.1 hl
    obtain ⟨a', ha'⟩ := (him y).2 ⟨hyE, hy1⟩
    exact ⟨a', hj (by rw [map_mul, hp, ha', hy])⟩
  have hpu : ¬ IsUnit p := fun h => by
    have := valuation_eq_one_of_isUnit v E j him h
    rw [hp] at this
    exact absurd this (ne_of_lt hlt)
  have hp0 : p ≠ 0 := fun h => h0 (by rw [← hp, h, map_zero])
  have hirr : Irreducible p := by
    refine ⟨hpu, fun a b hab => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨a', rfl⟩ := hdiv a hcon.1
    obtain ⟨b', rfl⟩ := hdiv b hcon.2
    have h1 : p * 1 = p * (p * (a' * b')) := by
      calc p * 1 = p * a' * (p * b') := by rw [mul_one]; exact hab
        _ = p * (p * (a' * b')) := by ring
    exact hpu (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp0 h1).symm)
  have key : ∀ (n : ℕ) (x : A), x ≠ 0 → v ϖ ^ n < v (j x) → ∃ m, Associated (p ^ m) x := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      rw [pow_zero] at hx
      exact absurd ((him (j x)).1 ⟨x, rfl⟩).2 (not_le.2 hx)
    | succ n ih =>
      intro x hx0 hx
      by_cases hu : IsUnit x
      · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.2 hu).symm⟩
      obtain ⟨x', rfl⟩ := hdiv x hu
      have hx'0 : x' ≠ 0 := fun h => hx0 (by rw [h, mul_zero])
      rw [map_mul, map_mul, hp, pow_succ, mul_comm] at hx
      obtain ⟨m, hm⟩ := ih x' hx'0 (lt_of_mul_lt_mul_left hx zero_le)
      exact ⟨m + 1, by rw [pow_succ, mul_comm]; exact hm.mul_left p⟩
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hirr, fun {x} hx => ?_⟩
  have hpos : 0 < v (j x) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 ((map_ne_zero_iff _ hj).2 hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hlt
  exact key n x hx hn

end Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure
