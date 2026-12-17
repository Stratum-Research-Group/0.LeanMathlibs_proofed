import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ValuationSeriesConvergence

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

private theorem le_of_forall_pos_le_max {a B : ℝ≥0} (h : ∀ ε : ℝ≥0, 0 < ε → a ≤ max ε B) : a ≤ B := by
  by_contra hc
  push Not at hc
  obtain ⟨ε, h1, h2⟩ := exists_between hc
  have := h ε (lt_of_le_of_lt zero_le h1)
  exact absurd (lt_of_le_of_lt this (max_lt h2 hc)) (lt_irrefl _)

private theorem exists_mul_pow_lt_of_lt_one (r q ε : ℝ≥0) (hq : q < 1) (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → r * q ^ n < ε := by
  by_cases hr : r = 0
  · exact ⟨0, fun n _ => by simp [hr, hε]⟩
  have hr' : 0 < r := pos_iff_ne_zero.2 hr
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hr') hq
  refine ⟨N, fun n hn => ?_⟩
  have h1 : q ^ n ≤ q ^ N := pow_le_pow_of_le_one zero_le hq.le hn
  have h2 : q ^ n * r < ε := (lt_div_iff₀ hr').1 (lt_of_le_of_lt h1 hN)
  rwa [mul_comm] at h2

private theorem eq_zero_of_le_mul_geom (r q a : ℝ≥0) (hq : q < 1) (h : ∀ n, a ≤ r * q ^ n) : a = 0 := by
  by_contra ha
  obtain ⟨N, hN⟩ := exists_mul_pow_lt_of_lt_one r q a hq (pos_iff_ne_zero.2 ha)
  exact absurd (lt_of_le_of_lt (h N) (hN N le_rfl)) (lt_irrefl _)

private theorem valuationHasSum_unique {a : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w a t) : s = t := by
  by_contra hne
  have hpos : 0 < w (s - t) := (Valuation.pos_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨N1, h1⟩ := hs _ hpos
  obtain ⟨N2, h2⟩ := ht _ hpos
  have e : s - t = (s - ∑ j ∈ Finset.range (max N1 N2), a j) - (t - ∑ j ∈ Finset.range (max N1 N2), a j) := by
    ring
  have hle := Valuation.map_sub w (s - ∑ j ∈ Finset.range (max N1 N2), a j)
    (t - ∑ j ∈ Finset.range (max N1 N2), a j)
  rw [← e] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle (max_lt (h1 _ (le_max_left _ _)) (h2 _ (le_max_right _ _))))

private theorem valuation_sub_sub_le_of_partial_sums {a b : ℕ → Ω} {s t k : Ω} {B : ℝ≥0} (N0 : ℕ) (hs : ValuationHasSum w a s) (ht : ValuationHasSum w b t)
    (hB : ∀ M, N0 ≤ M → w ((∑ j ∈ Finset.range M, a j) - (∑ j ∈ Finset.range M, b j) - k) ≤ B) :
    w (s - t - k) ≤ B := by
  apply le_of_forall_pos_le_max
  intro ε hε
  obtain ⟨N1, h1⟩ := hs ε hε
  obtain ⟨N2, h2⟩ := ht ε hε
  have e : s - t - k = ((s - ∑ j ∈ Finset.range (max N0 (max N1 N2)), a j) -
      (t - ∑ j ∈ Finset.range (max N0 (max N1 N2)), b j)) +
      ((∑ j ∈ Finset.range (max N0 (max N1 N2)), a j) - (∑ j ∈ Finset.range (max N0 (max N1 N2)), b j) - k) := by
    ring
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_sub _ _) ?_) ?_)
  · exact le_trans (max_le (h1 _ (by omega)).le (h2 _ (by omega)).le) (le_max_left _ _)
  · exact le_trans (hB _ (le_max_left _ _)) (le_max_right _ _)

private theorem exists_valuationHasSum (hΩ : ThickLocalUniformization.IsCompleteValuation w) (c : ℕ → Ω) (hc : ∀ i, 2 ≤ i → w (c i) ≤ 1) {δ : Ω}
    (hδ : w δ < 1) : ∃ s, ValuationHasSum w (fun i => c i * δ ^ i) s := by
  have hterm : ∀ N j, 2 ≤ N → N ≤ j → w (c j * δ ^ j) ≤ w δ ^ N := by
    intro N j hN hj
    rw [map_mul, map_pow]
    calc w (c j) * w δ ^ j ≤ 1 * w δ ^ j := mul_le_mul_of_nonneg_right (hc j (by omega)) zero_le
      _ = w δ ^ j := one_mul _
      _ ≤ w δ ^ N := pow_le_pow_of_le_one zero_le hδ.le hj
  have hdiff : ∀ N m, 2 ≤ N → N ≤ m →
      w ((∑ j ∈ Finset.range m, c j * δ ^ j) - ∑ j ∈ Finset.range N, c j * δ ^ j) ≤ w δ ^ N := by
    intro N m hN hm
    rw [Finset.sum_range_sub_sum_range hm]
    apply Valuation.map_sum_le
    intro j hj
    exact hterm N j hN (Finset.mem_filter.1 hj).2
  obtain ⟨y, hy⟩ := hΩ (fun n => ∑ j ∈ Finset.range n, c j * δ ^ j) (by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
    refine ⟨N + 2, fun m hm n hn => ?_⟩
    have h1 := hdiff (N + 2) m (by omega) hm
    have h2 := hdiff (N + 2) n (by omega) hn
    have h3 : w δ ^ (N + 2) ≤ w δ ^ N := pow_le_pow_of_le_one zero_le hδ.le (by omega)
    have e : (∑ j ∈ Finset.range m, c j * δ ^ j) - (∑ j ∈ Finset.range n, c j * δ ^ j) =
        ((∑ j ∈ Finset.range m, c j * δ ^ j) - ∑ j ∈ Finset.range (N + 2), c j * δ ^ j) -
        ((∑ j ∈ Finset.range n, c j * δ ^ j) - ∑ j ∈ Finset.range (N + 2), c j * δ ^ j) := by ring
    show w ((∑ j ∈ Finset.range m, c j * δ ^ j) - (∑ j ∈ Finset.range n, c j * δ ^ j)) < ε
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _)
      (max_lt (lt_of_le_of_lt h1 (lt_of_le_of_lt h3 hN)) (lt_of_le_of_lt h2 (lt_of_le_of_lt h3 hN))))
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => by rw [Valuation.map_sub_swap]; exact hN M hM⟩

private theorem valuation_pow_sub_pow_le (x y : Ω) (ρ : ℝ≥0) (hx : w x ≤ ρ) (hy : w y ≤ ρ) :
    ∀ n : ℕ, w (x ^ (n + 1) - y ^ (n + 1)) ≤ w (x - y) * ρ ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = x * (x ^ (n + 1) - y ^ (n + 1)) + y ^ (n + 1) * (x - y) := by
      ring
    rw [e]
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · rw [map_mul]
      calc w x * w (x ^ (n + 1) - y ^ (n + 1)) ≤ ρ * (w (x - y) * ρ ^ n) := mul_le_mul' hx ih
        _ = w (x - y) * ρ ^ (n + 1) := by ring
    · rw [map_mul, map_pow]
      calc w y ^ (n + 1) * w (x - y) ≤ ρ ^ (n + 1) * w (x - y) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hy _) zero_le
        _ = w (x - y) * ρ ^ (n + 1) := mul_comm _ _

private theorem valuation_partial_sum_sub_linear_le (c : ℕ → Ω) (hc : ∀ i, 2 ≤ i → w (c i) ≤ 1) (x y : Ω) (ρ : ℝ≥0) (hρ : ρ ≤ 1)
    (hx : w x ≤ ρ) (hy : w y ≤ ρ) (M : ℕ) (hM : 2 ≤ M) :
    w ((∑ j ∈ Finset.range M, c j * x ^ j) - (∑ j ∈ Finset.range M, c j * y ^ j) - c 1 * (x - y)) ≤
      w (x - y) * ρ := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 + 1 := ⟨M - 2, by omega⟩
  have hpeel : ∀ f : ℕ → Ω,
      ∑ j ∈ Finset.range (k + 1 + 1), f j = ∑ j ∈ Finset.range k, f (j + 1 + 1) + f 1 + f 0 :=
    fun f => by rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have e : (∑ j ∈ Finset.range (k + 1 + 1), c j * x ^ j) - (∑ j ∈ Finset.range (k + 1 + 1), c j * y ^ j) -
      c 1 * (x - y) = ∑ j ∈ Finset.range k, c (j + 1 + 1) * (x ^ (j + 1 + 1) - y ^ (j + 1 + 1)) := by
    rw [hpeel, hpeel]
    simp only [pow_zero, pow_one, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  apply Valuation.map_sum_le
  intro j _
  rw [map_mul]
  calc w (c (j + 1 + 1)) * w (x ^ (j + 1 + 1) - y ^ (j + 1 + 1)) ≤ 1 * (w (x - y) * ρ ^ (j + 1)) :=
        mul_le_mul' (hc _ (by omega)) (valuation_pow_sub_pow_le w x y ρ hx hy (j + 1))
    _ = w (x - y) * ρ ^ (j + 1) := one_mul _
    _ ≤ w (x - y) * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hρ (by omega)) zero_le

open Classical in
noncomputable def seriesSum (c : ℕ → Ω) (x : Ω) : Ω :=
  if h : ∃ s, ValuationHasSum w (fun i => c i * x ^ i) s then h.choose else 0

private theorem valuationHasSum_seriesSum (hΩ : ThickLocalUniformization.IsCompleteValuation w) (c : ℕ → Ω) (hc : ∀ i, 2 ≤ i → w (c i) ≤ 1) {x : Ω}
    (hx : w x < 1) : ValuationHasSum w (fun i => c i * x ^ i) (seriesSum w c x) := by
  have h := exists_valuationHasSum w hΩ c hc hx
  unfold seriesSum
  rw [dif_pos h]
  exact h.choose_spec

private theorem seriesSum_zero (hΩ : ThickLocalUniformization.IsCompleteValuation w) (c : ℕ → Ω) (hc : ∀ i, 2 ≤ i → w (c i) ≤ 1) :
    seriesSum w c 0 = c 0 := by
  have h0 : w (0 : Ω) < 1 := by rw [map_zero]; exact zero_lt_one
  refine valuationHasSum_unique w (valuationHasSum_seriesSum w hΩ c hc h0) (fun ε hε => ⟨1, fun M hM => ?_⟩)
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [hε]

private theorem valuation_seriesSum_sub_linear_le (hΩ : ThickLocalUniformization.IsCompleteValuation w) (c : ℕ → Ω) (hc : ∀ i, 2 ≤ i → w (c i) ≤ 1) (x y : Ω)
    (ρ : ℝ≥0) (hρ : ρ < 1) (hx : w x ≤ ρ) (hy : w y ≤ ρ) :
    w (seriesSum w c x - seriesSum w c y - c 1 * (x - y)) ≤ w (x - y) * ρ :=
  valuation_sub_sub_le_of_partial_sums w 2 (valuationHasSum_seriesSum w hΩ c hc (lt_of_le_of_lt hx hρ)) (valuationHasSum_seriesSum w hΩ c hc (lt_of_le_of_lt hy hρ))
    (fun M hM => valuation_partial_sum_sub_linear_le w c hc x y ρ hρ.le hx hy M hM)

private theorem exists_limit_of_valuation_sub_le_geom (hΩ : ThickLocalUniformization.IsCompleteValuation w) (x : ℕ → Ω) (s q : ℝ≥0) (hq : q < 1)
    (hx : ∀ n, w (x (n + 1) - x n) ≤ s * q ^ n) : ∃ y, ∀ n, w (x n - y) ≤ s * q ^ n := by
  have hmono : ∀ n k, w (x (n + k) - x n) ≤ s * q ^ n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x (n + (k + 1)) - x n = (x (n + k + 1) - x (n + k)) + (x (n + k) - x n) := by
        rw [← add_assoc]; ring
      rw [e]
      refine le_trans (w.map_add _ _) (max_le (le_trans (hx _) ?_) ih)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le (by omega)) zero_le
  have hxx : ∀ n m, w (x n - x m) ≤ max (s * q ^ n) (s * q ^ m) := by
    intro n m
    rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Valuation.map_sub_swap]; exact le_trans (hmono n k) (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact le_trans (hmono m k) (le_max_right _ _)
  obtain ⟨y, hy⟩ := hΩ x (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_mul_pow_lt_of_lt_one s q ε hq hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hxx m n) (max_lt (hN m hm) (hN n hn))⟩)
  refine ⟨y, fun n => ?_⟩
  apply le_of_forall_pos_le_max
  intro ε hε
  obtain ⟨N, hN⟩ := hy ε hε
  have e : x n - y = (x n - x (max n N)) + (x (max n N) - y) := by ring
  rw [e]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_trans (hxx n (max n N)) (le_trans (max_le le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le (le_max_left _ _)) zero_le)) (le_max_right _ _))
  · exact le_trans (hN _ (le_max_right _ _)).le (le_max_left _ _)

end ValuationSeriesConvergence

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSeriesConvergence in
theorem newtonUniqueRootOnDisc : NewtonUniqueRootOnDisc.{u} := by
  intro Ω _ w hΩ c T H hH0 hH1 hc1 hc hT
  obtain ⟨r, hr⟩ : ∃ r, w (c 0 - T) = r := ⟨_, rfl⟩
  rw [hr] at hT
  rw [hr]
  have hHne : H ≠ 0 := ne_of_gt hH0
  have hc10 : c 1 ≠ 0 := by
    intro h; rw [h, map_zero] at hc1; exact hHne hc1.symm
  obtain ⟨s, hs⟩ : ∃ s, s = r / H := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = s / H := ⟨_, rfl⟩
  have hsHr : s * H = r := by rw [hs]; exact div_mul_cancel₀ r hHne
  have hqH : q * H = s := by rw [hq]; exact div_mul_cancel₀ s hHne
  have hsH : s < H := by
    rw [hs, div_lt_iff₀ hH0]; rwa [sq] at hT
  have hs1 : s < 1 := lt_of_lt_of_le hsH hH1
  have hq1 : q < 1 := by rw [hq, div_lt_one hH0]; exact hsH
  have key : r * q = s * s := by rw [← hsHr, mul_assoc, mul_comm H q, hqH]
  let F : Ω → Ω := fun d => d - (seriesSum w c d - T) / c 1
  let x : ℕ → Ω := fun n => F^[n] 0
  have hx0 : x 0 = 0 := rfl
  have hxs : ∀ n, x (n + 1) = x n - (seriesSum w c (x n) - T) / c 1 := fun n => Function.iterate_succ_apply' F n 0
  have hwdiv : ∀ z : Ω, w (z / c 1) * H = w z := fun z => by
    rw [map_div₀, hc1]; exact div_mul_cancel₀ _ hHne
  have hstepB : ∀ n, w (seriesSum w c (x n) - T) ≤ r * q ^ n → w (x (n + 1) - x n) ≤ s * q ^ n := by
    intro n h
    have e : w (x (n + 1) - x n) * H = w (seriesSum w c (x n) - T) := by
      rw [hxs, sub_sub_cancel_left, Valuation.map_neg, hwdiv]
    refine le_of_mul_le_mul_right ?_ hH0
    rw [e]
    calc w (seriesSum w c (x n) - T) ≤ r * q ^ n := h
      _ = s * q ^ n * H := by rw [← hsHr]; ring
  have inv : ∀ n, w (x n) ≤ s ∧ w (seriesSum w c (x n) - T) ≤ r * q ^ n := by
    intro n
    induction n with
    | zero =>
      rw [hx0, seriesSum_zero w hΩ c hc, map_zero, hr, pow_zero, mul_one]
      exact ⟨zero_le, le_rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hst := hstepB n h2
      have hd : w (x (n + 1) - x n) ≤ s :=
        le_trans hst (le_trans (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hq1.le) zero_le) (mul_one s).le)
      have hx1 : w (x (n + 1)) ≤ s := by
        have e : x (n + 1) = (x (n + 1) - x n) + x n := by ring
        rw [e]; exact le_trans (w.map_add _ _) (max_le hd h1)
      refine ⟨hx1, ?_⟩
      have hz : (seriesSum w c (x n) - T) + c 1 * (x (n + 1) - x n) = 0 := by
        rw [hxs]; field_simp; ring
      have e : seriesSum w c (x (n + 1)) - T = (seriesSum w c (x (n + 1)) - seriesSum w c (x n) - c 1 * (x (n + 1) - x n)) +
          ((seriesSum w c (x n) - T) + c 1 * (x (n + 1) - x n)) := by ring
      rw [e, hz, add_zero]
      calc _ ≤ w (x (n + 1) - x n) * s := valuation_seriesSum_sub_linear_le w hΩ c hc _ _ s hs1 hx1 h1
        _ ≤ (s * q ^ n) * s := mul_le_mul_of_nonneg_right hst zero_le
        _ = r * q ^ (n + 1) := by
          have : s * q ^ n * s = (s * s) * q ^ n := by ring
          rw [this, ← key]; ring
  obtain ⟨δ, hδ⟩ := exists_limit_of_valuation_sub_le_geom w hΩ x s q hq1 (fun n => hstepB n (inv n).2)
  have hδs : w δ ≤ s := by
    have := hδ 0
    rwa [hx0, zero_sub, Valuation.map_neg, pow_zero, mul_one] at this
  have hδ1 : w δ < 1 := lt_of_le_of_lt hδs hs1
  have hroot : seriesSum w c δ = T := by
    have hle : ∀ n, w (seriesSum w c δ - T) ≤ r * q ^ n := by
      intro n
      have hdn : w (δ - x n) ≤ s * q ^ n := by rw [Valuation.map_sub_swap]; exact hδ n
      have e : seriesSum w c δ - T = (seriesSum w c δ - seriesSum w c (x n) - c 1 * (δ - x n)) +
          ((seriesSum w c (x n) - T) + c 1 * (δ - x n)) := by ring
      rw [e]
      refine le_trans (w.map_add _ _) (max_le ?_ (le_trans (w.map_add _ _) (max_le (inv n).2 ?_)))
      · calc _ ≤ w (δ - x n) * s := valuation_seriesSum_sub_linear_le w hΩ c hc _ _ s hs1 hδs (inv n).1
          _ ≤ (s * q ^ n) * H := mul_le_mul' hdn hsH.le
          _ = r * q ^ n := by rw [← hsHr]; ring
      · rw [map_mul, hc1]
        calc H * w (δ - x n) ≤ H * (s * q ^ n) := mul_le_mul_of_nonneg_left hdn zero_le
          _ = r * q ^ n := by rw [← hsHr]; ring
    exact sub_eq_zero.1 ((Valuation.zero_iff w).1 (eq_zero_of_le_mul_geom r q _ hq1 hle))
  refine ⟨δ, ?_, hroot ▸ valuationHasSum_seriesSum w hΩ c hc hδ1, ?_⟩
  · have hE := valuation_seriesSum_sub_linear_le w hΩ c hc δ 0 s hs1 hδs (by rw [map_zero]; exact zero_le)
    rw [hroot, seriesSum_zero w hΩ c hc, sub_zero] at hE
    have e1 : T - c 0 - c 1 * δ = -((c 0 - T) + c 1 * δ) := by ring
    rw [e1, Valuation.map_neg] at hE
    by_cases hδ0 : w δ = 0
    · have h0 : δ = 0 := (Valuation.zero_iff w).1 hδ0
      rw [h0, mul_zero, add_zero, hr] at hE
      rw [hδ0, zero_mul]
      exact (le_antisymm (le_trans hE (by rw [map_zero, zero_mul])) zero_le).symm
    · have hpos : 0 < w δ := pos_iff_ne_zero.2 hδ0
      have hcδ : w (c 1 * δ) = w δ * H := by rw [map_mul, hc1, mul_comm]
      have hlt : w ((c 0 - T) + c 1 * δ) < w (c 1 * δ) := by
        rw [hcδ]
        exact lt_of_le_of_lt hE (mul_lt_mul_of_pos_left hsH hpos)
      have h1 : w (c 1 * δ) ≤ w (c 0 - T) := by
        have e : c 1 * δ = ((c 0 - T) + c 1 * δ) - (c 0 - T) := by ring
        have := w.map_sub ((c 0 - T) + c 1 * δ) (c 0 - T)
        rw [← e] at this
        rcases le_max_iff.1 this with h | h
        · exact absurd h (not_le.2 hlt)
        · exact h
      have h2 : w (c 0 - T) ≤ w (c 1 * δ) := by
        have e : c 0 - T = ((c 0 - T) + c 1 * δ) + (-(c 1 * δ)) := by ring
        have := w.map_add ((c 0 - T) + c 1 * δ) (-(c 1 * δ))
        rw [← e, Valuation.map_neg] at this
        exact le_trans this (max_le hlt.le le_rfl)
      rw [← hcδ, ← hr]
      exact le_antisymm h1 h2
  · intro δ' hδ' hsum'
    have hδ'1 : w δ' < 1 := lt_of_lt_of_le hδ' hH1
    have hG' : seriesSum w c δ' = T := valuationHasSum_unique w (valuationHasSum_seriesSum w hΩ c hc hδ'1) hsum'
    by_contra hne
    have hρH : max (w δ') (w δ) < H := max_lt hδ' (lt_of_le_of_lt hδs hsH)
    have hE := valuation_seriesSum_sub_linear_le w hΩ c hc δ' δ (max (w δ') (w δ)) (lt_of_lt_of_le hρH hH1) (le_max_left _ _)
      (le_max_right _ _)
    rw [hG', hroot, sub_self, zero_sub, Valuation.map_neg, map_mul, hc1] at hE
    have hpos : 0 < w (δ' - δ) := (Valuation.pos_iff w).2 (sub_ne_zero.2 hne)
    have h3 := lt_of_le_of_lt hE (mul_lt_mul_of_pos_left hρH hpos)
    rw [mul_comm] at h3
    exact lt_irrefl _ h3

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
