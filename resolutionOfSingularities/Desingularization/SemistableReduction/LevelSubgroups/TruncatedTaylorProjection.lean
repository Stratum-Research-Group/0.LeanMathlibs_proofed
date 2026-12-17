import Desingularization.SemistableReduction.LevelSubgroups.PowerSeriesCodRestrict
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
open PowerSeries

section
variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (ψ : R →+* PowerSeries R) (b : R)

noncomputable def truncatedTaylorProjection (q : ℕ) (y : R) : R := ∑ n ∈ Finset.range q, coeff n (ψ y) * (-b) ^ n

lemma coeff_pow_neg_of_map_eq_C_add_X (hb : ψ b = C b + X) (n i : ℕ) :
    coeff i (ψ (-b) ^ n) = (-1) ^ n * (b ^ (n - i) * (n.choose i : R)) := by
  have e : ψ (-b) ^ n = C ((-1 : R) ^ n) *
      (((Polynomial.X + Polynomial.C b) ^ n : Polynomial R) : PowerSeries R) := by
    rw [map_neg, hb, neg_pow, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
      Polynomial.coe_C, map_pow, map_neg, map_one, add_comm]
  rw [e, coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

lemma sum_choose_mul_neg_one_pow_eq_zero {m k : ℕ} (hm : 0 < m) (hk : m ≤ k) :
    ∑ l ∈ Finset.range (m + 1), (m.choose l : R) * (-1) ^ (k - l) = 0 := by
  have h : ∀ l ∈ Finset.range (m + 1), (m.choose l : R) * (-1) ^ (k - l) =
      (-1) ^ (k - m) * ((1 : R) ^ l * (-1) ^ (m - l) * (m.choose l : R)) := by
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [one_pow, one_mul, mul_comm ((-1 : R) ^ (m - l)), mul_left_comm, ← pow_add]
    congr 2; omega
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← add_pow, add_neg_cancel, zero_pow hm.ne',
    mul_zero]

theorem coeff_truncatedTaylorProjection_eq_zero (hb : ψ b = C b + X)
    (hit : ∀ y l m, coeff l (ψ (coeff m (ψ y))) = ((l + m).choose l : R) * coeff (l + m) (ψ y))
    (N m : ℕ) (hm0 : 0 < m) (hm : m < p ^ N) (y : R) : coeff m (ψ (truncatedTaylorProjection ψ b (p ^ N) y)) = 0 := by
  set q := p ^ N with hq
  set D : ℕ → R := fun k => coeff k (ψ y) with hD
  let g : ℕ → ℕ → R := fun k l =>
    (k.choose m : R) * D k * b ^ (k - m) * ((m.choose l : R) * (-1) ^ (k - l))
  have hterm : ∀ n ∈ Finset.range q, ∀ l ∈ Finset.range (m + 1),
      coeff l (ψ (D n)) * coeff (m - l) (ψ (-b) ^ n) = if l + n < q then g (l + n) l else 0 := by
    intro n hn l hl
    have hn' : n < q := Finset.mem_range.1 hn
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [coeff_pow_neg_of_map_eq_C_add_X ψ b hb, hD, hit]
    split_ifs with h
    · by_cases hmk : m ≤ l + n
      · have hc : ((l + n).choose m : R) * (m.choose l : R) =
            ((l + n).choose l : R) * (n.choose (m - l) : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hl', Nat.add_sub_cancel_left]
        have e1 : n - (m - l) = l + n - m := by omega
        have e2 : (-1 : R) ^ n = (-1) ^ (l + n - l) := by rw [Nat.add_sub_cancel_left]
        simp only [g]
        rw [e1, e2]
        linear_combination (-(D (l + n) * b ^ (l + n - m) * (-1) ^ (l + n - l))) * hc
      · have h1 : n.choose (m - l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (l + n).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [g, h1, h2]
    · have := natCast_choose_add_eq_zero_of_le_add p (R := R) (N := N) (l := l) (n := n) (by omega) hn' (by omega)
      rw [this]; ring
  have hsum : ∀ l ∈ Finset.range (m + 1),
      ∑ n ∈ Finset.range q, (if l + n < q then g (l + n) l else 0) =
        ∑ k ∈ Finset.range q, g k l := by
    intro l hl
    have hl' : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hlq : l ≤ q := by omega
    rw [← Finset.sum_filter]
    have hf : (Finset.range q).filter (fun n => l + n < q) = Finset.range (q - l) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf]
    have hsplit := Finset.sum_range_add (fun k => g k l) l (q - l)
    rw [Nat.add_sub_cancel' hlq] at hsplit
    rw [hsplit, Finset.sum_eq_zero (s := Finset.range l), zero_add]
    intro k hk
    have : k.choose m = 0 := Nat.choose_eq_zero_of_lt (by simp at hk; omega)
    simp [g, this]
  have hk : ∀ k ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1), g k l = 0 := by
    intro k _
    simp only [g]
    rw [← Finset.mul_sum]
    by_cases hmk : m ≤ k
    · rw [sum_choose_mul_neg_one_pow_eq_zero hm0 hmk, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  calc coeff m (ψ (truncatedTaylorProjection ψ b q y))
      = ∑ n ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1),
          coeff l (ψ (D n)) * coeff (m - l) (ψ (-b) ^ n) := by
        simp only [truncatedTaylorProjection, map_sum, map_mul, map_pow, coeff_mul]
        exact Finset.sum_congr rfl fun n _ => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (ψ (coeff n (ψ y))) * coeff j (ψ (-b) ^ n)) m
    _ = ∑ n ∈ Finset.range q, ∑ l ∈ Finset.range (m + 1), (if l + n < q then g (l + n) l else 0) :=
        Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun l hl => hterm n hn l hl
    _ = ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range q, g k l := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl hsum
    _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero hk

end

end Desingularization.SemistableReduction.AnalyticFrames.HasseTaylorFlow
