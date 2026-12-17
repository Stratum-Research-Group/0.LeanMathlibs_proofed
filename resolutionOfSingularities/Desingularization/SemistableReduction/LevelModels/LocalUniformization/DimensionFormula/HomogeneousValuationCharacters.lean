import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CharacterValuations

universe u

section

variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem exists_valuation_eq_one_one_add [IsAlgClosed k] : ∃ u : k, vk u = 1 ∧ vk (1 + u) = 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  have h0 : u ^ 2 + u + 1 = 0 := by simpa [Polynomial.IsRoot] using hu
  have h3 : u ^ 3 = 1 := by linear_combination (u - 1) * h0
  have h1 : vk u = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le (three_ne_zero)).1 (by rw [← map_pow, h3, map_one])
  have h2 : u * (1 + u) = -1 := by linear_combination h0
  have h4 := congrArg vk h2
  rw [map_mul, h1, one_mul, Valuation.map_neg, map_one] at h4
  exact ⟨u, h1, h4⟩

theorem exists_unit_valuation_eq_one_zpow_sub_one [IsAlgClosed k] {d : ℤ} (hd : d ≠ 0) :
    ∃ x : kˣ, vk (x : k) = 1 ∧ vk (((x ^ d : kˣ) : k) - 1) = 1 := by
  obtain ⟨u, hu, hu1⟩ := exists_valuation_eq_one_one_add (vk := vk)
  obtain ⟨n, hn, hdn⟩ : ∃ n : ℕ, 0 < n ∧ (d = n ∨ d = -(n : ℤ)) :=
    ⟨d.natAbs, Int.natAbs_pos.mpr hd, Int.natAbs_eq d⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + u) hn
  have hvy : vk y = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 (by rw [← map_pow, hy, hu1])
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hvy; exact zero_ne_one hvy
  have hsub : vk (y ^ n - 1) = 1 := by rw [hy, add_sub_cancel_left, hu]
  refine ⟨Units.mk0 y hy0, hvy, ?_⟩
  rcases hdn with rfl | rfl
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
    exact hsub
  · rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0]
    have h5 : (y ^ n)⁻¹ - 1 = (y ^ n)⁻¹ * (1 - y ^ n) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ (pow_ne_zero n hy0)]
    rw [h5, map_mul, map_inv₀, map_pow, hvy, one_pow, inv_one, one_mul,
      Valuation.map_sub_swap]
    exact hsub

theorem exists_fin_valuation_eq_one_sub_valuation_eq_one [IsAlgClosed k] (n : ℕ) :
    ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1 := by
  obtain ⟨x, hx1, hxN⟩ := exists_unit_valuation_eq_one_zpow_sub_one (vk := vk) (d := (n.factorial : ℤ))
    (by exact_mod_cast n.factorial_ne_zero)
  rw [zpow_natCast, Units.val_pow_eq_pow_val] at hxN
  have hpow : ∀ m : ℕ, vk ((x : k) ^ m) = 1 := fun m => by rw [map_pow, hx1, one_pow]
  have key : ∀ m : ℕ, 0 < m → m ≤ n → vk ((x : k) ^ m - 1) = 1 := by
    intro m hm hmn
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hm hmn
    have h1 : (∑ t ∈ Finset.range c, ((x : k) ^ m) ^ t) * ((x : k) ^ m - 1)
        = (x : k) ^ n.factorial - 1 := by
      rw [geom_sum_mul, ← pow_mul, ← hc]
    have h2 : vk (∑ t ∈ Finset.range c, ((x : k) ^ m) ^ t) ≤ 1 :=
      vk.map_sum_le fun t _ => by rw [map_pow, hpow, one_pow]
    have h3 : vk ((x : k) ^ m - 1) ≤ 1 := vk.map_sub_le (hpow m).le (by rw [map_one])
    have h4 := congrArg vk h1
    rw [map_mul, hxN] at h4
    refine le_antisymm h3 ?_
    calc (1 : NNReal)
        = vk (∑ t ∈ Finset.range c, ((x : k) ^ m) ^ t) * vk ((x : k) ^ m - 1) := h4.symm
      _ ≤ 1 * vk ((x : k) ^ m - 1) := mul_le_mul' h2 le_rfl
      _ = vk ((x : k) ^ m - 1) := one_mul _
  have sub : ∀ a b : ℕ, b < a → a ≤ n → vk ((x : k) ^ a - (x : k) ^ b) = 1 := by
    intro a b hba han
    have h5 : (x : k) ^ a - (x : k) ^ b = (x : k) ^ b * ((x : k) ^ (a - b) - 1) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hba.le]
    rw [h5, map_mul, hpow, one_mul]
    exact key _ (Nat.sub_pos_of_lt hba) ((Nat.sub_le _ _).trans han)
  refine ⟨fun i => (x : k) ^ (i : ℕ), fun i => hpow _, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · rw [Valuation.map_sub_swap]
    exact sub _ _ h j.2.le
  · exact sub _ _ h i.2.le

end

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CharacterValuations
