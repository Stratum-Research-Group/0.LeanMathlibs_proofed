import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.PolytopeMonoid

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [DiscretelyValuedBaseSubfield vk]

theorem exists_valuation_eq_uniformizer_pow_of_lt_pow : ∀ (N : ℕ), ∀ x ∈ DiscretelyValuedBaseSubfield.E₀ vk, x ≠ 0 → vk x ≤ 1 → vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N < vk x →
    ∃ n : ℕ, vk x = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
  intro N
  induction N with
  | zero => intro x _ _ h1 h; rw [pow_zero] at h; exact absurd h (not_lt.mpr h1)
  | succ N ih =>
    intro x hx h0 h1 h
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    · obtain ⟨y, hy, hy1, rfl⟩ := DiscretelyValuedBaseSubfield.unif x hx h1
      have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
      rw [map_mul, pow_succ'] at h
      obtain ⟨n, hn⟩ := ih y hy hy0 hy1 (lt_of_mul_lt_mul_left' h)
      exact ⟨n + 1, by rw [map_mul, hn, pow_succ']⟩

theorem exists_valuation_eq_uniformizer_pow (x : k) (hx : x ∈ DiscretelyValuedBaseSubfield.E₀ vk) (h0 : x ≠ 0) (h1 : vk x ≤ 1) :
    ∃ n : ℕ, vk x = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff vk).mpr h0)) (DiscretelyValuedBaseSubfield.lt (vk := vk))
  exact exists_valuation_eq_uniformizer_pow_of_lt_pow N x hx h0 h1 hN

theorem exists_valuation_pow_eq_uniformizer_pow_of_aeval (x : k) (h0 : x ≠ 0) (h1 : vk x ≤ 1) (P : Polynomial (DiscretelyValuedBaseSubfield.E₀ vk)) (hP : P ≠ 0)
    (hPx : Polynomial.aeval x P = 0) : ∃ t : ℕ, 0 < t ∧ ∃ n : ℕ, vk x ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
  classical
  set f : ℕ → k := fun i => ((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) * x ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    rw [← hPx, Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => rfl
  have main : ∀ i j : ℕ, i < j → vk (f i) = vk (f j) → vk (f j) ≠ 0 →
      ∃ t : ℕ, 0 < t ∧ ∃ n : ℕ, vk x ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
    intro i j hij he hne
    have hxv : vk x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    have hfj : f j ≠ 0 := (Valuation.ne_zero_iff _).mp hne
    have hfi : f i ≠ 0 := (Valuation.ne_zero_iff _).mp (he ▸ hne)
    have haj : ((P.coeff j : DiscretelyValuedBaseSubfield.E₀ vk) : k) ≠ 0 := left_ne_zero_of_mul hfj
    have hai : ((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) ≠ 0 := left_ne_zero_of_mul hfi
    have hval : vk (((P.coeff i : DiscretelyValuedBaseSubfield.E₀ vk) : k) / ((P.coeff j : DiscretelyValuedBaseSubfield.E₀ vk) : k)) = vk x ^ (j - i) := by
      have hj' : j = (j - i) + i := by omega
      simp only [hf, map_mul, map_pow] at he
      rw [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).mpr haj)]
      have h3 : vk x ^ j = vk x ^ (j - i) * vk x ^ i := by rw [← pow_add, ← hj']
      rw [h3, ← mul_assoc] at he
      rw [mul_right_cancel₀ (pow_ne_zero i hxv) he, mul_comm]
    obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_pow _ (div_mem (P.coeff i).2 (P.coeff j).2) (div_ne_zero hai haj)
      (by rw [hval]; exact pow_le_one₀ zero_le h1)
    exact ⟨j - i, by omega, n, by rw [← hval, hn]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1)) (fun i => vk (f i))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hlead : vk (f P.natDegree) ≠ 0 := by
    refine (Valuation.ne_zero_iff _).mpr (mul_ne_zero ?_ (pow_ne_zero _ h0))
    have : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    exact fun h => this (Subtype.ext h)
  have hjne : vk (f j) ≠ 0 := by
    have h := hmax P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact fun h' => hlead (le_antisymm (h' ▸ h) zero_le)
  by_contra hcon
  have hlt : ∀ i ∈ Finset.range (P.natDegree + 1) \ {j}, vk (f i) < vk (f j) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hi2 (Finset.mem_singleton.mpr h)
    refine lt_of_le_of_ne (hmax i hi1) fun he => hcon ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact main i j h he hjne
    · exact main j i h he.symm (he ▸ hjne)
  have h := Valuation.map_sum_eq_of_lt vk hj hlt
  rw [hsum, map_zero] at h
  exact hjne h.symm

theorem exists_pow_valuation_eq_uniformizer_zpow (x : k) (h0 : x ≠ 0) : ∃ t : ℕ, 0 < t ∧ ∃ p : ℤ, vk x ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p := by
  have key : ∀ y : k, y ≠ 0 → vk y ≤ 1 → ∃ t : ℕ, 0 < t ∧ ∃ n : ℕ, vk y ^ t = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ n := by
    intro y hy0 hy1
    obtain ⟨P, hP, hPy⟩ := DiscretelyValuedBaseSubfield.alg (vk := vk) y
    exact exists_valuation_pow_eq_uniformizer_pow_of_aeval y hy0 hy1 P hP hPy
  rcases le_or_gt (vk x) 1 with h1 | h1
  · obtain ⟨t, ht, n, hn⟩ := key x h0 h1
    exact ⟨t, ht, n, by rw [hn, zpow_natCast]⟩
  · have hi : vk x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1.le
    obtain ⟨t, ht, n, hn⟩ := key x⁻¹ (inv_ne_zero h0) hi
    refine ⟨t, ht, -(n : ℤ), ?_⟩
    rw [map_inv₀, inv_pow] at hn
    rw [zpow_neg, zpow_natCast, ← hn, inv_inv]

theorem exists_common_pow_valuation_eq_uniformizer_zpow {ι : Type*} [Fintype ι] (x : ι → kˣ) :
    ∃ N : ℕ, 0 < N ∧ ∃ p : ι → ℤ, ∀ i, vk (x i : k) ^ N = vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ p i := by
  classical
  choose T hT P hP using fun i => exists_pow_valuation_eq_uniformizer_zpow (vk := vk) (x i : k) (x i).ne_zero
  refine ⟨∏ i, T i, Finset.prod_pos fun i _ => hT i, fun i => P i * ((∏ j ∈ Finset.univ.erase i, T j : ℕ) : ℤ), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ T (Finset.mem_univ i), pow_mul, hP i, ← zpow_natCast, ← zpow_mul]

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
