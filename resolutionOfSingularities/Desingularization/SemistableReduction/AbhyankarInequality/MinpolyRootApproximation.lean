import Desingularization.SemistableReduction.AbhyankarInequality.IntegralRootEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monic_natDegree_lt_of_val_derivative_coeff_lt_one (E : IntermediateField k Ω) {p : ℕ} (hp : 1 < p)
    (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (Q : Polynomial Ω) (hm : Q.Monic) (hQ : ∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) (θ : Ω)
    (hθ : w θ ≤ 1) (hev : w (Q.eval θ) < 1) (hall : ∀ i, w ((derivative Q).coeff i) < 1) :
    ∃ R : Polynomial Ω, R.Monic ∧ R.natDegree < Q.natDegree ∧
      (∀ i, R.coeff i ∈ E ∧ w (R.coeff i) ≤ 1) ∧ w (R.eval (θ ^ p)) < 1 := by
  have hp0 : p ≠ 0 := by omega
  have hsmall : ∀ n, ¬ p ∣ n → w (Q.coeff n) < 1 := by
    intro n hn
    cases n with
    | zero => exact absurd (dvd_zero p) hn
    | succ m =>
      have h := hall m
      rw [coeff_derivative, map_mul] at h
      have hc : ((m : Ω) + 1) = ((m + 1 : ℕ) : Ω) := by push_cast; ring
      rwa [hc, hnatp _ hn, mul_one] at h
  have hQd : 0 < Q.natDegree := natDegree_pos_of_val_eval_lt_one Q hm hev
  set d := Q.natDegree with hd
  have hpd : p ∣ d := by
    by_contra h
    have := hsmall d h
    rw [hd, hm.coeff_natDegree, map_one] at this
    exact lt_irrefl _ this
  set R := contract p Q with hR
  have hRc : ∀ n, R.coeff n = Q.coeff (n * p) := fun n => coeff_contract hp0 Q n
  obtain ⟨hRm, hRd⟩ := monic_and_natDegree_eq_of_coeff R (d / p)
    (by rw [hRc, Nat.div_mul_cancel hpd, hd, hm.coeff_natDegree])
    (fun i hi => by
      rw [hRc]
      apply coeff_eq_zero_of_natDegree_lt
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp hi)
  refine ⟨R, hRm, ?_, fun i => by rw [hRc]; exact hQ _, ?_⟩
  · rw [hRd]; exact Nat.div_lt_self hQd hp
  · have hDc : ∀ n, w ((Q - expand Ω p R).coeff n) < 1 := by
      intro n
      rw [coeff_sub, coeff_expand (by omega)]
      split_ifs with h
      · rw [hRc, Nat.div_mul_cancel h, sub_self, map_zero]; exact zero_lt_one
      · rw [sub_zero]; exact hsmall n h
    have h1 := val_eval_lt_one _ hDc hθ
    have he : R.eval (θ ^ p) = Q.eval θ - (Q - expand Ω p R).eval θ := by
      rw [eval_sub, expand_eval]; ring
    rw [he]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hev h1)

theorem exists_val_pow_pow_sub_lt_one_of_val_eval_lt_one [IsAlgClosed Ω] (E : IntermediateField k Ω) {p : ℕ} (hp : 1 < p)
    (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (u : Ω) (hu : w u ≤ 1) : ∀ d, ∀ Q : Polynomial Ω, Q.natDegree = d → Q.Monic →
      (∀ i, Q.coeff i ∈ E ∧ w (Q.coeff i) ≤ 1) → ∀ j, w (Q.eval (u ^ p ^ j)) < 1 →
      ∃ j', ∃ c ∈ E, w (u ^ p ^ j' - c) < 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Q hd hm hQ j hev
    have hθ : w (u ^ p ^ j) ≤ 1 := by rw [map_pow]; exact pow_le_one' hu _
    have hDi := derivative_coeff_mem_and_val_le_one E hnat Q hQ
    by_cases hD : w ((derivative Q).eval (u ^ p ^ j)) < 1
    · by_cases hex : ∃ i, w ((derivative Q).coeff i) = 1
      · obtain ⟨R, hRm, hRd, hRi, hRe⟩ := exists_monic_natDegree_lt_of_val_derivative_coeff_eq_one E hnat Q hm hQ _ hθ hev hD hex
        exact ih R.natDegree (hd ▸ hRd) R rfl hRm hRi j hRe
      · push Not at hex
        have hall : ∀ i, w ((derivative Q).coeff i) < 1 := fun i => lt_of_le_of_ne (hDi i).2 (hex i)
        obtain ⟨R, hRm, hRd, hRi, hRe⟩ := exists_monic_natDegree_lt_of_val_derivative_coeff_lt_one E hp hnatp Q hm hQ _ hθ hev hall
        rw [← pow_mul, ← pow_succ] at hRe
        exact ih R.natDegree (hd ▸ hRd) R rfl hRm hRi (j + 1) hRe
    · have hD1 : w ((derivative Q).eval (u ^ p ^ j)) = 1 :=
        le_antisymm (val_eval_le_one _ (fun i => (hDi i).2) hθ) (not_lt.mp hD)
      exact ⟨j, exists_mem_val_sub_lt_one_of_val_derivative_eval_eq_one E hnat hres Q hm hQ _ hθ hev hD1⟩

theorem val_root_minpoly_eq {E : IntermediateField k Ω} (hG : IsConjugateIsometric w E) {α : Ω} (hαi : IsIntegral E α) :
    ∀ r ∈ ((minpoly E α).map (algebraMap E Ω)).roots, w r = w α := by
  intro r hr
  have hm : ((minpoly E α).map (algebraMap E Ω)).Monic := (minpoly.monic hαi).map _
  have h := (mem_roots hm.ne_zero).mp hr
  rw [IsRoot, eval_map, ← aeval_def] at h
  exact hG α r hαi h

theorem exists_pow_val_sub_lt_of_isIntegral [IsAlgClosed Ω] (E : IntermediateField k Ω) (hG : IsConjugateIsometric w E) {p : ℕ}
    (hp : p.Prime) (hnat : ∀ n : ℕ, w (n : Ω) ≤ 1) (hnatp : ∀ n : ℕ, ¬ p ∣ n → w (n : Ω) = 1)
    (hres : ∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1)
    (hdiv : ∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (α : Ω) (hαi : IsIntegral E α) (hα0 : α ≠ 0) :
    ∃ m, ¬ ℓ ∣ m ∧ ∃ c ∈ E, w (α ^ m - c) < w c := by
  set P := (minpoly E α).map (algebraMap E Ω) with hP
  have hPm : P.Monic := (minpoly.monic hαi).map _
  have hroot := val_root_minpoly_eq hG hαi
  have hsp := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsp
  have hw0 : w (P.coeff 0) = w α ^ P.natDegree := by
    rw [hsp.coeff_zero_eq_prod_roots_of_monic hPm, map_mul, map_pow, w.map_neg, map_one, one_pow,
      one_mul, map_multiset_prod]
    have : P.roots.map w = Multiset.replicate P.roots.card (w α) :=
      Multiset.eq_replicate.mpr ⟨by simp, fun b hb => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb; exact hroot r hr⟩
    rw [this, Multiset.prod_replicate, hcard]
  have hc0E : P.coeff 0 ∈ E := by rw [hP, coeff_map]; exact Subtype.mem _
  have hn0 : P.natDegree ≠ 0 := by
    rw [hP, natDegree_map]; exact (minpoly.natDegree_pos hαi).ne'
  obtain ⟨a, m₀, hm₀, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 ℓ hℓ.one_lt.ne'
  have hpℓ : ¬ p ∣ ℓ ^ a := fun h =>
    hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨b, hbE, hb⟩ := hdiv _ hpℓ _ hc0E
  have hwb : w (α ^ m₀) = w b := by
    refine (pow_left_inj₀ zero_le zero_le (pow_ne_zero a hℓ.ne_zero)).mp ?_
    rw [hb, hw0, hn, map_pow, ← pow_mul, mul_comm]
  have hα0' : w (α ^ m₀) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ((w.ne_zero_iff).mpr hα0)
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hwb; exact hα0' hwb
  set u := α ^ m₀ / b with hu
  have hu1 : w u = 1 := by rw [hu, map_div₀, hwb, div_self]; rw [← hwb]; exact hα0'
  have hbi : IsIntegral E b⁻¹ := by
    have := isIntegral_algebraMap (R := E) (A := Ω) (x := (⟨b⁻¹, inv_mem hbE⟩ : E))
    simpa using this
  have hui : IsIntegral E u := by rw [hu, div_eq_mul_inv]; exact (hαi.pow m₀).mul hbi
  set Q₀ := (minpoly E u).map (algebraMap E Ω) with hQ₀
  have hQm : Q₀.Monic := (minpoly.monic hui).map _
  have hQi : ∀ i, Q₀.coeff i ∈ E ∧ w (Q₀.coeff i) ≤ 1 := by
    intro i
    refine ⟨by rw [hQ₀, coeff_map]; exact Subtype.mem _, ?_⟩
    exact val_coeff_le_one_of_val_roots_le_one Q₀ hQm (fun r hr => by rw [val_root_minpoly_eq hG hui r hr, hu1]) i
  have hQe : w (Q₀.eval (u ^ p ^ 0)) < 1 := by
    rw [pow_zero, pow_one, hQ₀, eval_map, ← aeval_def, minpoly.aeval, map_zero]; exact zero_lt_one
  obtain ⟨j, c', hc'E, hc'⟩ := exists_val_pow_pow_sub_lt_one_of_val_eval_lt_one E hp.one_lt hnat hnatp hres u hu1.le _ Q₀ rfl hQm hQi 0 hQe
  have hwuj : w (u ^ p ^ j) = 1 := by rw [map_pow, hu1, one_pow]
  have hwc' : w c' = 1 := by
    rw [← hwuj]; apply Valuation.map_eq_of_sub_lt; rw [Valuation.map_sub_swap, hwuj]; exact hc'
  refine ⟨m₀ * p ^ j, ?_, c' * b ^ p ^ j, mul_mem hc'E (pow_mem hbE _), ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
    · exact hm₀ h
    · exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h))
  · have hαu : α ^ m₀ = u * b := by rw [hu, div_mul_cancel₀ _ hb0]
    have he : α ^ (m₀ * p ^ j) - c' * b ^ p ^ j = (u ^ p ^ j - c') * b ^ p ^ j := by
      rw [pow_mul, hαu, mul_pow]; ring
    have hbpos : 0 < w (b ^ p ^ j) := by
      rw [map_pow]; exact pow_pos (lt_of_le_of_ne zero_le (Ne.symm ((w.ne_zero_iff).mpr hb0))) _
    rw [he, map_mul, map_mul, hwc', one_mul]
    calc w (u ^ p ^ j - c') * w (b ^ p ^ j) < 1 * w (b ^ p ^ j) :=
          mul_lt_mul_of_pos_right hc' hbpos
      _ = w (b ^ p ^ j) := one_mul _

end Desingularization.SemistableReduction.ImmediateExtensions.GaloisPGroup
