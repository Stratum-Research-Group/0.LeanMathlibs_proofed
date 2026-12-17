import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius

def IsMaxOfRange (X : ℝ) (T : ℕ → ℝ) (N : ℕ) : Prop := (∀ n ≤ N, T n ≤ X) ∧ ∃ n ≤ N, X = T n

lemma IsMaxOfRange.apply_le {X : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) {n : ℕ} (hn : n ≤ N) : T n ≤ X :=
  h.1 n hn

lemma IsMaxOfRange.mul_le_iff {X Y c : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hc : 0 ≤ c) :
    c * X ≤ Y ↔ ∀ n ≤ N, c * T n ≤ Y := by
  constructor
  · intro hX n hn
    exact (mul_le_mul_of_nonneg_left (h.1 n hn) hc).trans hX
  · intro hT
    obtain ⟨n, hn, rfl⟩ := h.2
    exact hT n hn

lemma IsMaxOfRange.congr {X : ℝ} {T T' : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hT : ∀ n ≤ N, T n = T' n) :
    IsMaxOfRange X T' N := by
  refine ⟨fun n hn => (hT n hn) ▸ h.1 n hn, ?_⟩
  obtain ⟨n, hn, rfl⟩ := h.2
  exact ⟨n, hn, hT n hn⟩

lemma IsMaxOfRange.succ {X : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) :
    IsMaxOfRange (max X (T (N + 1))) T (N + 1) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rcases Nat.lt_or_ge n (N + 1) with h' | h'
    · exact (h.1 n (by omega)).trans (le_max_left _ _)
    · have : n = N + 1 := by omega
      subst this
      exact le_max_right _ _
  · rcases le_total X (T (N + 1)) with h' | h'
    · exact ⟨N + 1, le_rfl, max_eq_right h'⟩
    · obtain ⟨n, hn, hX⟩ := h.2
      exact ⟨n, by omega, by rw [max_eq_left h', hX]⟩

lemma IsMaxOfRange.zero (T : ℕ → ℝ) : IsMaxOfRange (T 0) T 0 :=
  ⟨fun n hn => by rw [Nat.le_zero.1 hn], 0, le_rfl, rfl⟩

lemma pow_mul_pow_mul_pow_le_pow_iff {r D Z : ℝ} {n M : ℕ} (hr : 0 ≤ r) (hD : 0 ≤ D) (hZ : 0 < Z) (hn : 0 < n)
    (hnM : n ∣ M) (hM : 0 < M) :
    r ^ M * (D ^ (M / n) * Z ^ (M - M / n)) ≤ Z ^ M ↔ r ^ n * D ≤ Z := by
  obtain ⟨q, rfl⟩ := hnM
  have hq : 0 < q := Nat.pos_of_mul_pos_left hM
  have hdiv : n * q / n = q := Nat.mul_div_cancel_left q hn
  rw [hdiv]
  have hqn : q ≤ n * q := Nat.le_mul_of_pos_left q hn
  have hsplit : Z ^ (n * q) = Z ^ q * Z ^ (n * q - q) := by
    rw [← pow_add]
    congr 1
    omega
  have hl : r ^ (n * q) * (D ^ q * Z ^ (n * q - q)) = (r ^ n * D) ^ q * Z ^ (n * q - q) := by
    rw [mul_pow, ← pow_mul]
    ring
  have hZq : 0 < Z ^ (n * q - q) := by positivity
  rw [hl, hsplit, mul_le_mul_iff_of_pos_right hZq,
    pow_le_pow_iff_left₀ (by positivity) hZ.le (by omega)]

theorem pow_mul_le_pow_mul_pow_iff {D : ℕ → ℝ} {ν M : ℕ} {Z P nmb r : ℝ} (hD : ∀ n, 0 ≤ D n) (hZ : 0 < Z) (hP : 0 < P)
    (hM : 0 < M)
    (hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M)
    (hb : IsMaxOfRange nmb (fun n => P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) ν) (hr : 0 ≤ r) :
    r ^ M * nmb ≤ P ^ M * Z ^ M ↔ r ≤ 1 ∧ ∀ n, 1 ≤ n → n ≤ ν → r ^ n * D n ≤ Z := by
  rw [hb.mul_le_iff (by positivity)]
  have hPM : 0 < P ^ M := by positivity
  have key : ∀ n, r ^ M * (P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) ≤ P ^ M * Z ^ M ↔
      r ^ M * (D n ^ (M / n) * Z ^ (M - M / n)) ≤ Z ^ M := fun n => by
    rw [show r ^ M * (P ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) =
      P ^ M * (r ^ M * (D n ^ (M / n) * Z ^ (M - M / n))) by ring,
      mul_le_mul_iff_of_pos_left hPM]
  simp only [key]
  have h0 : r ^ M * (D 0 ^ (M / 0) * Z ^ (M - M / 0)) ≤ Z ^ M ↔ r ≤ 1 := by
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [mul_le_iff_le_one_left (by positivity), pow_le_one_iff_of_nonneg hr (by omega)]
  constructor
  · intro h
    refine ⟨h0.1 (h 0 (Nat.zero_le _)), fun n h1 hn => ?_⟩
    exact (pow_mul_pow_mul_pow_le_pow_iff hr (hD n) hZ h1 (hdvd n h1 hn) hM).1 (h n hn)
  · rintro ⟨h1, h2⟩ n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0.2 h1
    · exact (pow_mul_pow_mul_pow_le_pow_iff hr (hD n) hZ hpos (hdvd n hpos hn) hM).2 (h2 n hpos hn)

theorem sup_le_iff_pow_mul_le {D : ℕ → ℝ} {ν : ℕ} {Z supValue r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hle : ∀ n, D n * r ^ n ≤ supValue) (hex : ∃ n, D n * r ^ n = supValue) (hD0 : D 0 ≤ Z)
    (hD : ∀ n, 0 ≤ D n)
    (hν : ∀ n, D n ≤ D ν) : supValue ≤ Z ↔ ∀ n, 1 ≤ n → n ≤ ν → r ^ n * D n ≤ Z := by
  constructor
  · intro h n _ _
    rw [mul_comm]
    exact (hle n).trans h
  · intro h
    obtain ⟨n, hn⟩ := hex
    rw [← hn]
    have small : ∀ m, m ≤ ν → D m * r ^ m ≤ Z := fun m hm => by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simpa using hD0
      · rw [mul_comm]
        exact h m hpos hm
    rcases le_or_gt n ν with h' | h'
    · exact small n h'
    · refine le_trans ?_ (small ν le_rfl)
      exact mul_le_mul (hν n) (pow_le_pow_of_le_one hr0 hr1 h'.le) (by positivity) (hD ν)

theorem isMaxOfRange_mul_pow {D : ℕ → ℝ} {ν : ℕ} {maxValue t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hle : ∀ n, D n * t ^ n ≤ maxValue) (hex : ∃ n, D n * t ^ n = maxValue) (hD : ∀ n, 0 ≤ D n)
    (hν : ∀ n, D n ≤ D ν) : IsMaxOfRange maxValue (fun n => D n * t ^ n) ν := by
  refine ⟨fun n _ => hle n, ?_⟩
  obtain ⟨n, hn⟩ := hex
  rcases le_or_gt n ν with h' | h'
  · exact ⟨n, h', hn.symm⟩
  · refine ⟨ν, le_rfl, le_antisymm ?_ (hle ν)⟩
    rw [← hn]
    exact mul_le_mul (hν n) (pow_le_pow_of_le_one ht0 ht1 h'.le) (by positivity) (hD ν)

lemma IsMaxOfRange.unique {X Y : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (h' : IsMaxOfRange Y T N) : X = Y := by
  obtain ⟨n, hn, hX⟩ := h.2
  obtain ⟨m, hm, hY⟩ := h'.2
  exact le_antisymm (hX ▸ h'.1 n hn) (hY ▸ h.1 m hm)

lemma IsMaxOfRange.const_mul {X c : ℝ} {T : ℕ → ℝ} {N : ℕ} (h : IsMaxOfRange X T N) (hc : 0 ≤ c) :
    IsMaxOfRange (c * X) (fun n => c * T n) N := by
  refine ⟨fun n hn => mul_le_mul_of_nonneg_left (h.1 n hn) hc, ?_⟩
  obtain ⟨n, hn, rfl⟩ := h.2
  exact ⟨n, hn, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
