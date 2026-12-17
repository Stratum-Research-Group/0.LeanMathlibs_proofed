import Desingularization.ReductionOrder.CoeffwiseCloseness

open PowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

open Classical in
noncomputable def reductionOrder (x : PowerSeries P) : ℕ∞ :=
  if h : ∃ n, 1 ≤ ‖coeff n x‖ then (Nat.find h : ℕ∞) else ⊤

lemma reductionOrder_eq_top_iff {x : PowerSeries P} : reductionOrder x = ⊤ ↔ ∀ n, ‖coeff n x‖ < 1 := by
  classical
  unfold reductionOrder
  split_ifs with h
  · simp only [ENat.coe_ne_top, false_iff, not_forall, not_lt]; exact h
  · simp only [true_iff]; intro n; by_contra hc; exact h ⟨n, not_lt.1 hc⟩

lemma reductionOrder_eq_coe_iff {x : PowerSeries P} {m : ℕ} :
    reductionOrder x = m ↔ 1 ≤ ‖coeff m x‖ ∧ ∀ n, n < m → ‖coeff n x‖ < 1 := by
  classical
  unfold reductionOrder
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    simp only [not_le]
  · simp only [ENat.top_ne_coe, false_iff, not_and]
    intro h1; exact absurd ⟨m, h1⟩ h

lemma reductionOrder_eq_of_isCloseCoeffwise {x y : PowerSeries P} (h : IsCloseCoeffwise x y) : reductionOrder x = reductionOrder y := by
  have key : ∀ {x y : PowerSeries P}, IsCloseCoeffwise x y → ∀ n, 1 ≤ ‖coeff n x‖ → 1 ≤ ‖coeff n y‖ := by
    intro x y h n hn
    by_contra hc; push Not at hc
    have e1 : coeff n x = coeff n (x - y) + coeff n y := by rw [map_sub]; ring
    have h2 := norm_add_lt_one (h n) hc
    rw [← e1] at h2; linarith
  have e : ∀ n, 1 ≤ ‖coeff n x‖ ↔ 1 ≤ ‖coeff n y‖ := fun n => ⟨key h n, key h.symm n⟩
  classical
  unfold reductionOrder
  have hex : (∃ n, 1 ≤ ‖coeff n x‖) ↔ (∃ n, 1 ≤ ‖coeff n y‖) := exists_congr e
  by_cases hx : ∃ n, 1 ≤ ‖coeff n x‖
  · have hy := hex.1 hx
    rw [dif_pos hx, dif_pos hy, Nat.cast_inj]
    exact (Nat.find_congr' (fun {n} => e n))
  · have hy : ¬ ∃ n, 1 ≤ ‖coeff n y‖ := fun h' => hx (hex.2 h')
    rw [dif_neg hx, dif_neg hy]

lemma reductionOrder_add (x y : PowerSeries P) : min (reductionOrder x) (reductionOrder y) ≤ reductionOrder (x + y) := by
  by_cases htop : reductionOrder (x + y) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨m, hm0⟩ := ENat.ne_top_iff_exists.1 htop
    have h := hm0.symm
    have hm := (reductionOrder_eq_coe_iff.1 h).1
    rw [map_add] at hm
    have : 1 ≤ ‖coeff m x‖ ∨ 1 ≤ ‖coeff m y‖ := by
      by_contra hc; push Not at hc; linarith [norm_add_lt_one hc.1 hc.2]
    have low : ∀ z : PowerSeries P, 1 ≤ ‖coeff m z‖ → reductionOrder z ≤ m := by
      intro z hz
      by_cases hzt : reductionOrder z = ⊤
      · exact absurd hz (not_le.2 (reductionOrder_eq_top_iff.1 hzt m))
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hzt
        have hz' := hk.symm
        rw [hz', Nat.cast_le]; by_contra hc; push Not at hc
        exact absurd hz (not_le.2 ((reductionOrder_eq_coe_iff.1 hz').2 m hc))
    rcases this with hx | hy
    · rw [h]; exact (min_le_left _ _).trans (low x hx)
    · rw [h]; exact (min_le_right _ _).trans (low y hy)

lemma reductionOrder_eq_zero_iff {x : PowerSeries P} : reductionOrder x = 0 ↔ 1 ≤ ‖constantCoeff x‖ := by
  have := reductionOrder_eq_coe_iff (x := x) (m := 0)
  simp only [Nat.cast_zero, not_lt_zero', false_implies, implies_true, and_true, coeff_zero_eq_constantCoeff_apply] at this
  exact this

lemma isCloseCoeffwise_zero_iff {x : PowerSeries P} : IsCloseCoeffwise x 0 ↔ reductionOrder x = ⊤ := by
  rw [reductionOrder_eq_top_iff]; simp [IsCloseCoeffwise]

lemma reductionOrder_mul {x y : PowerSeries P} (hx : HasIntegralCoeffs x) (hy : HasIntegralCoeffs y) : reductionOrder (x * y) = reductionOrder x + reductionOrder y := by
  classical
  by_cases hat : reductionOrder x = ⊤
  · rw [hat, top_add, ← isCloseCoeffwise_zero_iff]; exact isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (isCloseCoeffwise_zero_iff.2 hat) hy
  by_cases hbt : reductionOrder y = ⊤
  · rw [hbt, add_top, ← isCloseCoeffwise_zero_iff, mul_comm]; exact isCloseCoeffwise_zero_mul_of_hasIntegralCoeffs (isCloseCoeffwise_zero_iff.2 hbt) hx
  obtain ⟨a, ha0⟩ := ENat.ne_top_iff_exists.1 hat
  obtain ⟨b, hb0⟩ := ENat.ne_top_iff_exists.1 hbt
  have ha := ha0.symm; have hb := hb0.symm
  rw [ha, hb]
  have ha' := reductionOrder_eq_coe_iff.1 ha; have hb' := reductionOrder_eq_coe_iff.1 hb
  have hxa : ‖coeff a x‖ = 1 := le_antisymm (hx a) ha'.1
  have hyb : ‖coeff b y‖ = 1 := le_antisymm (hy b) hb'.1
  have small : ∀ i j : ℕ, i + j ≤ a + b → (i, j) ≠ (a, b) → ‖coeff i x * coeff j y‖ < 1 := by
    intro i j hij hne
    rw [norm_mul]
    rcases lt_or_ge i a with hi | hi
    · calc ‖coeff i x‖ * ‖coeff j y‖ ≤ ‖coeff i x‖ * 1 := mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ha'.2 i hi
    · have hj : j < b := by
        rcases lt_or_ge j b with hj | hj
        · exact hj
        · exfalso; apply hne; ext <;> simp <;> omega
      calc ‖coeff i x‖ * ‖coeff j y‖ ≤ 1 * ‖coeff j y‖ := mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hb'.2 j hj
  rw [← Nat.cast_add, reductionOrder_eq_coe_iff]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_mul, norm_sum_eq_one _ _ (a, b) (by simp) (by rw [norm_mul, hxa, hyb, one_mul])]
    intro i hi hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    exact small i.1 i.2 hi.le hne
  · rw [coeff_mul]
    refine norm_sum_lt_one _ _ fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    refine small i.1 i.2 (by omega) ?_
    intro h; rw [Prod.ext_iff] at h; simp at h; omega

lemma reductionOrder_pow {x : PowerSeries P} (hx : HasIntegralCoeffs x) (n : ℕ) : reductionOrder (x ^ n) = n * reductionOrder x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [reductionOrder_eq_zero_iff, constantCoeff_one, norm_one]
  | succ n ih => rw [pow_succ, reductionOrder_mul (hx.pow n) hx, ih]; push_cast; ring

end Desingularization.NilpotentDerivations.OrderIdeals
