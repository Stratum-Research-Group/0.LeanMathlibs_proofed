import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
open scoped NNReal
open MvPowerSeries

namespace Desingularization.SemistableReduction.LevelSubrings

theorem nnreal_mul_lt_mul_of_lt_of_le {x y x' y' : ℝ≥0} (h1 : x < x') (h2 : y ≤ y') (hy' : 0 < y') : x * y < x' * y' :=
  calc x * y ≤ x * y' := mul_le_mul' le_rfl h2
    _ < x' * y' := mul_lt_mul_of_pos_right h1 hy'

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0) {σ : Type} [Finite σ] [LinearOrder σ]

noncomputable def weightedValue (r : ℝ≥0) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) : ℝ≥0 := w (coeff d F) * r ^ (Finsupp.degree d)

theorem exists_weightedValue_max_lex_least (r : ℝ≥0) (hr1 : r < 1) (F : MvPowerSeries σ K) (A : ℝ≥0) (hA : ∀ d, w (coeff d F) ≤ A)
    (d₁ : σ →₀ ℕ) (h1 : 0 < weightedValue w r F d₁) :
    ∃ d', (∀ d, weightedValue w r F d ≤ weightedValue w r F d') ∧ ∀ d, toLex d < toLex d' → weightedValue w r F d < weightedValue w r F d' := by
  classical
  have hA0 : 0 < A := lt_of_lt_of_le (pos_iff_ne_zero.mpr (left_ne_zero_of_mul h1.ne')) (hA d₁)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos h1 hA0) hr1
  have hbig : ∀ d, n₀ ≤ Finsupp.degree d → weightedValue w r F d < weightedValue w r F d₁ := by
    intro d hd
    calc weightedValue w r F d ≤ A * r ^ (Finsupp.degree d) := mul_le_mul' (hA d) le_rfl
      _ ≤ A * r ^ n₀ := mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le' hr1.le hd)
      _ < weightedValue w r F d₁ := by rwa [lt_div_iff₀' hA0] at hn₀
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) n₀).toFinset with hT
  have hnT : ∀ d, d ∉ T → n₀ ≤ Finsupp.degree d := by
    intro d hd
    rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hd
    exact hd.le
  have hd₁T : d₁ ∈ T := by
    by_contra h
    exact lt_irrefl _ (hbig d₁ (hnT d₁ h))
  obtain ⟨dm, hdmT, hmax⟩ := T.exists_max_image (weightedValue w r F) ⟨d₁, hd₁T⟩
  have hglob : ∀ d, weightedValue w r F d ≤ weightedValue w r F dm := by
    intro d
    by_cases hd : d ∈ T
    · exact hmax d hd
    · exact ((hbig d (hnT d hd)).trans_le (hmax d₁ hd₁T)).le
  obtain ⟨d', hd'D, hmin⟩ := (T.filter (fun d => weightedValue w r F d = weightedValue w r F dm)).exists_min_image (fun d => toLex d)
    ⟨dm, Finset.mem_filter.mpr ⟨hdmT, rfl⟩⟩
  have hd'eq : weightedValue w r F d' = weightedValue w r F dm := (Finset.mem_filter.mp hd'D).2
  refine ⟨d', fun d => hd'eq ▸ hglob d, fun d hlt => ?_⟩
  refine lt_of_le_of_ne (hd'eq ▸ hglob d) fun heq => ?_
  have hdT : d ∈ T := by
    by_contra h
    have h2 := (hbig d (hnT d h)).trans_le (hmax d₁ hd₁T)
    rw [heq, hd'eq] at h2
    exact lt_irrefl _ h2
  exact absurd hlt (not_lt.mpr (hmin d (Finset.mem_filter.mpr ⟨hdT, heq.trans hd'eq⟩)))

theorem valuation_coeff_add_mul_eq_of_weightedValue_max (r : ℝ≥0) (hr0 : 0 < r) (a b : MvPowerSeries σ K) (d' e' : σ →₀ ℕ)
    (ha1 : ∀ d, weightedValue w r a d ≤ weightedValue w r a d') (ha2 : ∀ d, toLex d < toLex d' → weightedValue w r a d < weightedValue w r a d')
    (hb1 : ∀ d, weightedValue w r b d ≤ weightedValue w r b e') (hb2 : ∀ d, toLex d < toLex e' → weightedValue w r b d < weightedValue w r b e')
    (hpa : 0 < weightedValue w r a d') (hpb : 0 < weightedValue w r b e') :
    w (coeff (d' + e') (a * b)) = w (coeff d' a) * w (coeff e' b) := by
  classical
  rw [coeff_mul, ← map_mul]
  refine Valuation.map_sum_eq_of_lt w (j := (d', e')) (f := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 a * coeff p.2 b)
    (by simp) ?_
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
  have hsum : p.1 + p.2 = d' + e' := by simpa using hp1
  have hne : p ≠ (d', e') := fun h => hp2 (Finset.mem_singleton.mpr h)
  have key : weightedValue w r a p.1 * weightedValue w r b p.2 < weightedValue w r a d' * weightedValue w r b e' := by
    rcases lt_trichotomy (toLex p.1) (toLex d') with h | h | h
    · exact nnreal_mul_lt_mul_of_lt_of_le (ha2 _ h) (hb1 _) hpb
    · have h1 : p.1 = d' := toLex.injective h
      have h2 : p.2 = e' := by rw [h1] at hsum; exact add_left_cancel hsum
      exact absurd (Prod.ext h1 h2) hne
    · have h3 : toLex p.2 < toLex e' := by
        by_contra hge
        have h4 : toLex d' + toLex e' < toLex p.1 + toLex p.2 := add_lt_add_of_lt_of_le h (not_lt.mp hge)
        have h5 : toLex p.1 + toLex p.2 = toLex d' + toLex e' := congrArg toLex hsum
        rw [h5] at h4
        exact lt_irrefl _ h4
      rw [mul_comm (weightedValue w r a p.1), mul_comm (weightedValue w r a d')]
      exact nnreal_mul_lt_mul_of_lt_of_le (hb2 _ h3) (ha1 _) hpa
  have e1 : weightedValue w r a p.1 * weightedValue w r b p.2 = w (coeff p.1 a * coeff p.2 b) * r ^ (Finsupp.degree (d' + e')) := by
    rw [← hsum, map_add, pow_add, map_mul]; unfold weightedValue; ring
  have e2 : weightedValue w r a d' * weightedValue w r b e' = w (coeff d' a * coeff e' b) * r ^ (Finsupp.degree (d' + e')) := by
    rw [map_add, pow_add, map_mul]; unfold weightedValue; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right' key

theorem valuation_coeff_mul_coeff_le_of_linearOrder (a b : MvPowerSeries σ K) (A B C : ℝ≥0) (ha : ∀ d, w (coeff d a) ≤ A) (hb : ∀ d, w (coeff d b) ≤ B)
    (hab : ∀ n, w (coeff n (a * b)) ≤ C) (d e : σ →₀ ℕ) : w (coeff d a) * w (coeff e b) ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  set x := w (coeff d a) * w (coeff e b) with hx
  have hx0 : 0 < x := lt_of_le_of_lt zero_le' hlt
  set N := Finsupp.degree d + Finsupp.degree e with hN
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ C < x * r ^ N := by
    have hq : C / x < 1 := (div_lt_one hx0).mpr hlt
    by_cases hN0 : N = 0
    · exact ⟨1 / 2, by norm_num, by norm_num [NNReal.half_lt_self], by rw [hN0, pow_zero, mul_one]; exact hlt⟩
    · obtain ⟨s, hs1, hs2⟩ := exists_between hq
      have hs0 : 0 < s := lt_of_le_of_lt zero_le' hs1
      refine ⟨s ^ ((N : ℝ)⁻¹), NNReal.rpow_pos hs0, NNReal.rpow_lt_one hs2 (by positivity), ?_⟩
      rw [NNReal.rpow_inv_natCast_pow s hN0]
      rwa [div_lt_iff₀' hx0] at hs1
  have hpa0 : 0 < weightedValue w r a d := mul_pos (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hx0.ne')) (pow_pos hr0 _)
  have hpb0 : 0 < weightedValue w r b e := mul_pos (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hx0.ne')) (pow_pos hr0 _)
  obtain ⟨d', ha1, ha2⟩ := exists_weightedValue_max_lex_least w r hr1 a A ha d hpa0
  obtain ⟨e', hb1, hb2⟩ := exists_weightedValue_max_lex_least w r hr1 b B hb e hpb0
  have hmul := valuation_coeff_add_mul_eq_of_weightedValue_max w r hr0 a b d' e' ha1 ha2 hb1 hb2 (hpa0.trans_le (ha1 d)) (hpb0.trans_le (hb1 e))
  have h1 : x * r ^ N = weightedValue w r a d * weightedValue w r b e := by rw [hx, hN, pow_add]; unfold weightedValue; ring
  have h2 : weightedValue w r a d * weightedValue w r b e ≤ weightedValue w r a d' * weightedValue w r b e' := mul_le_mul' (ha1 d) (hb1 e)
  have h3 : weightedValue w r a d' * weightedValue w r b e' ≤ w (coeff d' a) * w (coeff e' b) :=
    mul_le_mul' (mul_le_of_le_one_right' (pow_le_one₀ zero_le' hr1.le)) (mul_le_of_le_one_right' (pow_le_one₀ zero_le' hr1.le))
  have h4 := hab (d' + e')
  rw [hmul] at h4
  exact absurd (hr.trans_le ((h1 ▸ h2).trans (h3.trans h4))) (lt_irrefl _)

end

theorem mvPowerSeries_gauss_lemma {K : Type*} [Field K] (w : Valuation K ℝ≥0) {σ : Type} [Finite σ] (a b : MvPowerSeries σ K) (A B C : ℝ≥0)
    (ha : ∀ d, w (coeff d a) ≤ A) (hb : ∀ d, w (coeff d b) ≤ B) (hab : ∀ n, w (coeff n (a * b)) ≤ C) (d e : σ →₀ ℕ) :
    w (coeff d a) * w (coeff e b) ≤ C := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO (WellOrderingRel (α := σ))
  exact valuation_coeff_mul_coeff_le_of_linearOrder w a b A B C ha hb hab d e

end Desingularization.SemistableReduction.LevelSubrings
