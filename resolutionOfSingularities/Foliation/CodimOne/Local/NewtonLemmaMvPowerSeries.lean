import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian
import Foliation.Algebra.HenselNonMonic

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

namespace Foliation.CodimOne.Local

open IsLocalRing Polynomial

theorem isUnit_add_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] {a b : R} (ha : IsUnit a)
    (hb : b ∈ maximalIdeal R) : IsUnit (a + b) := by
  by_contra h
  have : a ∈ maximalIdeal R := by
    have := (maximalIdeal R).sub_mem ((mem_maximalIdeal _).2 h) hb
    simpa using this
  exact this ha

section PS

variable {σ κ : Type*} [Field κ]

theorem mvPowerSeries_constantCoeff_eq_zero_of_mem_maximalIdeal [IsLocalRing (MvPowerSeries σ κ)] {f : MvPowerSeries σ κ}
    (hf : f ∈ maximalIdeal (MvPowerSeries σ κ)) : MvPowerSeries.constantCoeff f = 0 := by
  by_contra h
  apply (mem_maximalIdeal _).1 hf
  exact ⟨⟨f, MvPowerSeries.invOfUnit f (Units.mk0 _ h), MvPowerSeries.mul_invOfUnit f _ rfl,
    MvPowerSeries.invOfUnit_mul f _ rfl⟩, rfl⟩

theorem mvPowerSeries_coeff_eq_zero_of_mem_maximalIdeal_pow [IsLocalRing (MvPowerSeries σ κ)] (M : ℕ) {f : MvPowerSeries σ κ}
    (hf : f ∈ maximalIdeal (MvPowerSeries σ κ) ^ M) (n : σ →₀ ℕ) (hn : n.degree < M) :
    MvPowerSeries.coeff n f = 0 := by
  classical
  induction M generalizing f n with
  | zero => omega
  | succ M ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun x => MvPowerSeries.coeff n x = 0) hf ?_ ?_
    · intro a ha b hb
      show MvPowerSeries.coeff n (a * b) = 0
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hdeg : p.1.degree + p.2.degree = n.degree := by rw [← hp, _root_.map_add]
      by_cases h1 : p.1.degree < M
      · rw [ih ha p.1 h1, zero_mul]
      · have h2 : p.2.degree = 0 := by omega
        rw [(Finsupp.degree_eq_zero_iff _).1 h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          mvPowerSeries_constantCoeff_eq_zero_of_mem_maximalIdeal hb, mul_zero]
    · intro x y hx hy
      show MvPowerSeries.coeff n (x + y) = 0
      rw [_root_.map_add, hx, hy, add_zero]

theorem monomial_dvd_of_coeff (a : σ →₀ ℕ) (f : MvPowerSeries σ κ)
    (h : ∀ n, ¬ a ≤ n → MvPowerSeries.coeff n f = 0) : MvPowerSeries.monomial a (1 : κ) ∣ f := by
  classical
  refine ⟨(show MvPowerSeries σ κ from fun m => MvPowerSeries.coeff (m + a) f), ?_⟩
  ext n
  rw [MvPowerSeries.coeff_monomial_mul]
  split_ifs with h1
  · rw [one_mul]
    show MvPowerSeries.coeff n f = MvPowerSeries.coeff (n - a + a) f
    rw [tsub_add_cancel_of_le h1]
  · exact h n h1

theorem coeff_monomial_mul_eq_zero_of_not_le (a n : σ →₀ ℕ) (h : ¬ a ≤ n) (g : MvPowerSeries σ κ) :
    MvPowerSeries.coeff n (MvPowerSeries.monomial a (1 : κ) * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_monomial_mul, if_neg h]

theorem monomial_dvd_of_approximations [IsLocalRing (MvPowerSeries σ κ)] (a : σ →₀ ℕ) (z : MvPowerSeries σ κ)
    (hz : ∀ M : ℕ, ∃ g t, t ∈ maximalIdeal (MvPowerSeries σ κ) ^ M ∧ z = MvPowerSeries.monomial a 1 * g + t) :
    MvPowerSeries.monomial a (1 : κ) ∣ z := by
  apply monomial_dvd_of_coeff
  intro n hn
  obtain ⟨g, t, ht, rfl⟩ := hz (n.degree + 1)
  rw [_root_.map_add, coeff_monomial_mul_eq_zero_of_not_le a n hn, mvPowerSeries_coeff_eq_zero_of_mem_maximalIdeal_pow _ ht n (by omega), add_zero]

theorem newtonLemma_mvPowerSeries [Finite σ] [HenselianLocalRing (MvPowerSeries σ κ)]
    (f : (MvPowerSeries σ κ)[X]) (e0 h w δ : MvPowerSeries σ κ) (hh : h ≠ 0) (hw : IsUnit w)
    (hδ : δ ∈ maximalIdeal (MvPowerSeries σ κ)) (hf : f.eval e0 = h ^ 2 * δ)
    (hf' : f.derivative.eval e0 = w * h) :
    ∃ z, z ∈ maximalIdeal (MvPowerSeries σ κ) ∧ f.eval (e0 + h * z) = 0 ∧
      (∃ w', IsUnit w' ∧ f.derivative.eval (e0 + h * z) = w' * h) ∧
      (∀ a : σ →₀ ℕ, δ ∈ Ideal.span {MvPowerSeries.monomial a (1 : κ)} →
        z ∈ Ideal.span {MvPowerSeries.monomial a (1 : κ)}) ∧
      ∀ t, t ∈ maximalIdeal (MvPowerSeries σ κ) → f.eval (e0 + h * t) = 0 → t = z := by
  set T := taylor e0 f with hTdef
  set Qp := T.divX.divX with hQp
  have hT : T = C (f.eval e0) + C (f.derivative.eval e0) * X + X ^ 2 * Qp := by
    have e1 := divX_mul_X_add T
    have e2 := divX_mul_X_add T.divX
    rw [coeff_divX, zero_add] at e2
    rw [hTdef, taylor_coeff_zero, taylor_coeff_one] at *
    rw [← e1, ← e2, hQp]
    ring
  have hfe : ∀ t, f.eval (e0 + h * t) = h ^ 2 * (δ + w * t + t ^ 2 * Qp.eval (h * t)) := by
    intro t
    have := taylor_eval e0 f (h * t)
    rw [← hTdef, hT, add_comm (h * t) e0] at this
    rw [← this, hf, hf']
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  let G : (MvPowerSeries σ κ)[X] := C δ + C w * X + X ^ 2 * Qp.comp (C h * X)
  have hG : ∀ t, G.eval t = δ + w * t + t ^ 2 * Qp.eval (h * t) := by
    intro t; simp [G, eval_comp]
  have hG'0 : G.derivative.eval 0 = w := by
    simp [G, derivative_mul]
  have hG0 : G.eval 0 = δ := by rw [hG]; simp
  obtain ⟨z, hz, hzm⟩ := Algebra.exists_root_of_henselian_nonmonic G 0 (by rw [hG0]; exact hδ) (by rw [hG'0]; exact hw)
  rw [sub_zero] at hzm
  have hGz : G.eval z = 0 := hz.eq_zero
  have hG'z : IsUnit (G.derivative.eval z) := by
    obtain ⟨q, hq⟩ := sub_dvd_eval_sub z 0 G.derivative
    rw [sub_zero, hG'0] at hq
    have : G.derivative.eval z = w + z * q := by rw [← hq]; ring
    rw [this]
    exact isUnit_add_of_mem_maximalIdeal hw (Ideal.mul_mem_right _ _ hzm)
  refine ⟨z, hzm, ?_, ?_, ?_, ?_⟩
  · rw [hfe, ← hG, hGz, mul_zero]
  · obtain ⟨q, hq⟩ := sub_dvd_eval_sub (e0 + h * z) e0 f.derivative
    rw [add_sub_cancel_left, hf'] at hq
    refine ⟨w + z * q, isUnit_add_of_mem_maximalIdeal hw (Ideal.mul_mem_right _ _ hzm), ?_⟩
    have : f.derivative.eval (e0 + h * z) = w * h + h * z * q := by rw [← hq]; ring
    rw [this]; ring
  · intro a ha
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 ha
    rw [Ideal.mem_span_singleton]
    apply monomial_dvd_of_approximations
    have hzeq : w * z = -δ - z * (z * Qp.eval (h * z)) := by
      have := hG z; rw [hGz] at this; linear_combination -this
    obtain ⟨u, hu⟩ := hw
    set R := z * Qp.eval (h * z) with hR
    intro M
    induction M with
    | zero => exact ⟨0, z, by simp, by ring⟩
    | succ M ih =>
      obtain ⟨g, t, ht, hzt⟩ := ih
      refine ⟨(↑u⁻¹ : MvPowerSeries σ κ) * (-d - g * R),
        -((↑u⁻¹ : MvPowerSeries σ κ) * (t * R)), ?_, ?_⟩
      · apply (Ideal.neg_mem_iff _).2
        apply Ideal.mul_mem_left
        rw [pow_succ]
        exact Ideal.mul_mem_mul ht (Ideal.mul_mem_right _ _ hzm)
      · have hz' : z = (↑u⁻¹ : MvPowerSeries σ κ) * (w * z) := by
          rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hz', hzeq, ← hd, hzt]
        ring
  · intro t ht hft
    have hGt : G.eval t = 0 := by
      rw [hfe, ← hG] at hft
      rcases mul_eq_zero.1 hft with h1 | h1
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1) hh
      · exact h1
    symm
    refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hGz hGt ?_ hG'z
    intro hu
    exact (mem_maximalIdeal _).1 (Ideal.sub_mem _ hzm ht) hu

end PS

end Foliation.CodimOne.Local
