import Desingularization.SemistableReduction.PthRootSeries.ArtinSchreierSolutionCoeff
open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc

def CoeffTendstoZeroOnClosedDisc {P : Type u} [NormedField P] (z : PowerSeries P) (r : ℝ) : Prop :=
  Tendsto (fun m => ‖coeff m z‖ * r ^ m) atTop (𝓝 0)

theorem exists_lt_one_forall_lt_le (a : ℕ → ℝ) (h : ∀ n, 0 < n → a n < 1) :
    ∀ N, ∃ ρ < 1, ∀ n < N, 0 < n → a n ≤ ρ
  | 0 => ⟨0, zero_lt_one, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨ρ, hρ, hρN⟩ := exists_lt_one_forall_lt_le a h N
    refine ⟨max ρ (if 0 < N then a N else 0), max_lt hρ (by split_ifs with h0; exacts [h N h0, one_pos]),
      fun n hn hn0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact (hρN n hn hn0).trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [if_pos hn0])

theorem norm_sub_le_max {P : Type u} [NormedField P] [IsUltrametricDist P] (a b : P) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max a (-b)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem norm_artinSchreierSolutionCoeff_mul_pow_le_max (K : ℕ → P) (z0 : P) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n) :
    ‖artinSchreierSolutionCoeff p K z0 n‖ * r ^ n ≤
      max (if p ∣ n then (‖artinSchreierSolutionCoeff p K z0 (n / p)‖ * r ^ (n / p)) ^ p else 0) (‖K n‖ * r ^ n) := by
  rw [artinSchreierSolutionCoeff_of_pos p K z0 hn]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_max _ _) (by positivity)).trans ?_
  rw [max_mul_of_nonneg _ _ (by positivity)]
  refine max_le_max ?_ le_rfl
  split_ifs with h
  · rw [norm_pow, mul_pow, ← pow_mul, Nat.div_mul_cancel h]
  · simp

theorem coeffTendstoZeroOnClosedDisc_artinSchreierSolution (K : ℕ → P) (z0 : P) {r : ℝ} (hr : 0 ≤ r)
    (hK0 : Tendsto (fun n => ‖K n‖ * r ^ n) atTop (𝓝 0)) (hK1 : ∀ n, 0 < n → ‖K n‖ * r ^ n < 1) :
    CoeffTendstoZeroOnClosedDisc (mk (artinSchreierSolutionCoeff p K z0)) r := by
  have hp1 := hp.out.one_lt
  set w : ℕ → ℝ := fun n => ‖artinSchreierSolutionCoeff p K z0 n‖ * r ^ n with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hK0) (1 / 2) (by norm_num)
  obtain ⟨ρ0, hρ0, hρ0N⟩ := exists_lt_one_forall_lt_le _ hK1 N0
  set ρ := max ρ0 (1 / 2) with hρdef
  have hρ1 : ρ < 1 := max_lt hρ0 (by norm_num)
  have hρ0' : 0 ≤ ρ := le_max_of_le_right (by norm_num)
  have hKρ : ∀ n, 0 < n → ‖K n‖ * r ^ n ≤ ρ := by
    intro n hn
    by_cases h : n < N0
    · exact (hρ0N n h hn).trans (le_max_left _ _)
    · have := hN0 n (not_lt.1 h)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this.le.trans (le_max_right _ _)
  have step1 : ∀ n, 0 < n → w n ≤ ρ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    refine (norm_artinSchreierSolutionCoeff_mul_pow_le_max p K z0 hr hn).trans (max_le ?_ (hKρ n hn))
    split_ifs with h
    · have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn h) hp.out.pos
      have := ih (n / p) (Nat.div_lt_self hn hp1) hq
      calc (‖artinSchreierSolutionCoeff p K z0 (n / p)‖ * r ^ (n / p)) ^ p ≤ ρ ^ p :=
            pow_le_pow_left₀ (hw0 _) this p
        _ ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0' hρ1.le hp.out.one_lt.le
        _ = ρ := pow_one ρ
    · exact hρ0'
  rw [CoeffTendstoZeroOnClosedDisc, Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hK0) δ hδ0
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hδ0 hρ1
  have step2 : ∀ j, ∀ n, (N1 + 1) * p ^ j ≤ n → w n ≤ max δ (ρ ^ p ^ j) := by
    intro j
    induction j with
    | zero =>
      intro n hn
      simp only [pow_zero, mul_one] at hn
      exact (step1 n (by omega)).trans (by simp)
    | succ j ih =>
      intro n hn
      have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
      have hKn : ‖K n‖ * r ^ n ≤ δ := by
        have := hN1 n (le_trans (by nlinarith [Nat.one_le_pow (j+1) p hp.out.pos]) hn)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this.le
      refine (norm_artinSchreierSolutionCoeff_mul_pow_le_max p K z0 hr hn0).trans (max_le ?_ (hKn.trans (le_max_left _ _)))
      split_ifs with h
      · have hq : (N1 + 1) * p ^ j ≤ n / p := by
          rw [Nat.le_div_iff_mul_le hp.out.pos, mul_assoc, ← pow_succ]; exact hn
        have h1 := ih (n / p) hq
        calc (‖artinSchreierSolutionCoeff p K z0 (n / p)‖ * r ^ (n / p)) ^ p ≤ (max δ (ρ ^ p ^ j)) ^ p :=
              pow_le_pow_left₀ (hw0 _) h1 p
          _ = max (δ ^ p) ((ρ ^ p ^ j) ^ p) := by
              rcases le_total δ (ρ ^ p ^ j) with h2 | h2
              · rw [max_eq_right h2, max_eq_right (pow_le_pow_left₀ hδ0.le h2 p)]
              · rw [max_eq_left h2, max_eq_left (pow_le_pow_left₀ (by positivity) h2 p)]
          _ ≤ max δ (ρ ^ p ^ (j + 1)) := by
              refine max_le_max ?_ (by rw [← pow_mul, pow_succ])
              calc δ ^ p ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ1 hp1.le
                _ = δ := pow_one _
      · positivity
  refine ⟨(N1 + 1) * p ^ J, fun n hn => ?_⟩
  rw [coeff_mk, Real.dist_eq, sub_zero, abs_of_nonneg (hw0 n)]
  have := step2 J n hn
  have hJ' : ρ ^ p ^ J ≤ ρ ^ J := pow_le_pow_of_le_one hρ0' hρ1.le (Nat.lt_pow_self hp1).le
  exact this.trans_lt (max_lt hδε (hJ'.trans_lt hJ |>.trans hδε))

theorem coeff_eq_of_pow_sub_self_eq {z K : PowerSeries P} (hz : z ^ p - z = K) (n : ℕ) :
    coeff n K = (if p ∣ n then coeff (n / p) z ^ p else 0) - coeff n z := by
  rw [← hz, map_sub, coeff_pow_char p]

theorem not_coeffTendstoZeroOnClosedDisc_of_pow_sub_self_eq {z K : PowerSeries P} (hz : z ^ p - z = K) {D s r : ℝ} (hs : 0 < s) (hD : 1 < D)
    (h1 : ‖coeff 1 K‖ = D / s) (hpi : ∀ i, 0 < i → ‖coeff (p ^ i) K‖ ≤ D / s ^ p ^ i)
    (hr : s / D ≤ r) : ¬ CoeffTendstoZeroOnClosedDisc z r := by
  have hp1 := hp.out.one_lt
  have key : ∀ j, ‖coeff (p ^ j) z‖ = (D / s) ^ p ^ j := by
    intro j
    induction j with
    | zero =>
      have := coeff_eq_of_pow_sub_self_eq p hz 1
      rw [if_neg (Nat.Prime.not_dvd_one hp.out), zero_sub] at this
      simp only [pow_zero, pow_one]
      rw [← h1, this, norm_neg]
    | succ j ih =>
      have := coeff_eq_of_pow_sub_self_eq p hz (p ^ (j + 1))
      rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero j)), pow_succ, Nat.mul_div_cancel _ hp.out.pos] at this
      have e : coeff (p ^ j * p) z = coeff (p ^ j) z ^ p + -coeff (p ^ j * p) K := by
        rw [this]; ring
      have hN : 1 < p ^ j * p := by nlinarith [Nat.one_le_pow j p hp.out.pos]
      have hlt : ‖-coeff (p ^ j * p) K‖ < ‖coeff (p ^ j) z ^ p‖ := by
        rw [norm_neg, norm_pow, ih, ← pow_mul]
        refine (hpi (j + 1) (Nat.succ_pos j) |>.trans_eq (by rw [pow_succ])).trans_lt ?_
        rw [div_pow]
        apply div_lt_div_of_pos_right _ (by positivity)
        calc D = D ^ 1 := (pow_one D).symm
          _ < D ^ (p ^ j * p) := pow_lt_pow_right₀ hD hN
      rw [pow_succ, e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
        max_eq_left hlt.le, norm_pow, ih, ← pow_mul]
  intro hdec
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdec) 1 one_pos
  have hpN : N ≤ p ^ N := (Nat.lt_pow_self hp1).le
  have := hN (p ^ N) hpN
  rw [Real.dist_eq, sub_zero, key, ← mul_pow] at this
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have h1' : 1 ≤ D / s * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left hr (by linarith : (0:ℝ) ≤ D)
    rw [mul_div_cancel₀ _ (by linarith : D ≠ 0)] at this
    linarith
  rw [abs_of_nonneg (by positivity)] at this
  exact absurd this (not_lt.2 (one_le_pow₀ h1'))

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierOnDisc
