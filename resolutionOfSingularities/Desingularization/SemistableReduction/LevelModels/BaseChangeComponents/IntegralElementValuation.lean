import Mathlib
universe u_1 u_2

theorem Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_le_one_of_isIntegral {O : Type u_1} {L : Type u_2} [CommRing O] [Field L] [Algebra O L]
    (v : Valuation L NNReal) (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) {x : L} (hx : IsIntegral O x) :
    v x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra hlt
  push Not at hlt
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hp
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at hp
    simp at hp
  have hsum : x ^ p.natDegree =
      -(∑ i ∈ Finset.range p.natDegree, algebraMap O L (p.coeff i) * x ^ i) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hp
  have hle : v (x ^ p.natDegree) ≤ v x ^ (p.natDegree - 1) := by
    rw [hsum, Valuation.map_neg]
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow]
    have hi' : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.1 hi
      omega
    calc v (algebraMap O L (p.coeff i)) * v x ^ i ≤ 1 * v x ^ (p.natDegree - 1) :=
          mul_le_mul' (hv _) (pow_le_pow_right₀ hlt.le hi')
      _ = v x ^ (p.natDegree - 1) := one_mul _
  rw [map_pow] at hle
  have hlt' : v x ^ (p.natDegree - 1) < v x ^ p.natDegree := pow_lt_pow_right₀ hlt (by omega)
  exact absurd hle (not_le.2 hlt')

theorem Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_aeval_eq_zero_of_natDegree_le {O : Type u_1} {L : Type u_2} [CommRing O] [Field L] [Algebra O L]
    (v : Valuation L NNReal) (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (n : ℕ)
    (p : Polynomial (integralClosure O L)) (hpn : p.natDegree ≤ n) (x : L)
    (hpx : Polynomial.aeval x p = 0) (hc : ∃ i, v ((p.coeff i : integralClosure O L) : L) = 1)
    (hxv : v x ≤ 1) :
    ∃ a b : integralClosure O L, v (b : L) = 1 ∧ x * b = a := by
  have hA : ∀ c : integralClosure O L, v (c : L) ≤ 1 := fun c =>
    Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_le_one_of_isIntegral v hv ((mem_integralClosure_iff O L).1 c.2)
  have hsmul : ∀ q : Polynomial (integralClosure O L), Polynomial.aeval x q = 0 →
      ((q.leadingCoeff : L) * x) ∈ integralClosure O L := by
    intro q hq
    have h := isIntegral_leadingCoeff_smul q x hq
    rw [Algebra.smul_def] at h
    exact (mem_integralClosure_iff O L).2 (isIntegral_trans _ h)
  have lead : ∀ q : Polynomial (integralClosure O L), Polynomial.aeval x q = 0 →
      v (q.leadingCoeff : L) = 1 → ∃ a b : integralClosure O L, v (b : L) = 1 ∧ x * b = a := by
    intro q hq h1
    exact ⟨⟨_, hsmul q hq⟩, q.leadingCoeff, h1, mul_comm _ _⟩
  have step : ∀ q : Polynomial (integralClosure O L), Polynomial.aeval x q = 0 →
      (∃ i, v ((q.coeff i : integralClosure O L) : L) = 1) → v (q.leadingCoeff : L) ≠ 1 →
      0 < q.natDegree ∧ ∃ r : Polynomial (integralClosure O L), r.natDegree ≤ q.natDegree - 1 ∧
        Polynomial.aeval x r = 0 ∧ ∃ i, v ((r.coeff i : integralClosure O L) : L) = 1 := by
    intro q hq ⟨i, hi⟩ hne
    have hi_le : i ≤ q.natDegree := by
      by_contra h
      push Not at h
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h] at hi
      simp at hi
    have hi_ne : i ≠ q.natDegree := by
      rintro rfl
      exact hne hi
    have hpos : 0 < q.natDegree := by omega
    have hlt : v (q.leadingCoeff : L) < 1 := lt_of_le_of_ne (hA _) hne
    let c : integralClosure O L := ⟨_, hsmul q hq⟩
    have hcv : v (c : L) < 1 := by
      show v ((q.leadingCoeff : L) * x) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hxv) hlt
    refine ⟨hpos, q.eraseLead + Polynomial.C c * Polynomial.X ^ (q.natDegree - 1), ?_, ?_, ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.eraseLead_natDegree_le _) (Polynomial.natDegree_C_mul_X_pow_le _ _))
    · have e := congrArg (Polynomial.aeval x) (Polynomial.eraseLead_add_C_mul_X_pow q)
      rw [hq, map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] at e
      rw [map_add, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have hxd : x ^ q.natDegree = x * x ^ (q.natDegree - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hxd] at e
      have hc' : algebraMap (integralClosure O L) L c = (q.leadingCoeff : L) * x := rfl
      have hl : algebraMap (integralClosure O L) L q.leadingCoeff = (q.leadingCoeff : L) := rfl
      rw [hc']
      rw [hl] at e
      linear_combination e
    · by_cases hid : i = q.natDegree - 1
      · refine ⟨q.natDegree - 1, ?_⟩
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
          Polynomial.eraseLead_coeff_of_ne _ (by omega), Subalgebra.coe_add]
        rw [← hid]
        rw [Valuation.map_add_eq_of_lt_left v (by rw [hi]; exact hcv)]
        exact hi
      · refine ⟨i, ?_⟩
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_neg hid, add_zero,
          Polynomial.eraseLead_coeff_of_ne _ hi_ne]
        exact hi
  induction n generalizing p with
  | zero =>
    by_cases h1 : v (p.leadingCoeff : L) = 1
    · exact lead p hpx h1
    · have := (step p hpx hc h1).1
      omega
  | succ n ih =>
    by_cases h1 : v (p.leadingCoeff : L) = 1
    · exact lead p hpx h1
    · obtain ⟨hpos, r, hr, hrx, hrc⟩ := step p hpx hc h1
      exact ih r (by omega) hrx hrc

theorem Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_algebraMap_eq_one_of_isUnit {O : Type u_1} {L : Type u_2} [CommRing O] [Field L] [Algebra O L]
    (v : Valuation L NNReal) (hv : ∀ a : O, v (algebraMap O L a) ≤ 1) (a : O) (ha : IsUnit a) :
    v (algebraMap O L a) = 1 := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : v (algebraMap O L (u : O)) * v (algebraMap O L ((u⁻¹ : Units O) : O)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm (hv _) ?_
  by_contra hlt
  push Not at hlt
  have h2 := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt (hv ((u⁻¹ : Units O) : O))
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_isAlgebraic {O : Type u_1} {L : Type u_2} [CommRing O] [Field L] [Algebra O L]
    (v : Valuation L NNReal) [IsDomain O] [IsDiscreteValuationRing O]
    (hinj : Function.Injective (algebraMap O L)) (hv : ∀ a : O, v (algebraMap O L a) ≤ 1)
    {x : L} (hx : IsAlgebraic O x) (hxv : v x ≤ 1) :
    ∃ a b : integralClosure O L, v (b : L) = 1 ∧ x * b = a := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : algebraMap O L ϖ ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap O L)]
    exact fun h => hϖ.ne_zero (hinj h)
  have key : ∀ c : O, ∀ q : Polynomial O, q ≠ 0 → q.leadingCoeff = c → Polynomial.aeval x q = 0 →
      ∃ r : Polynomial O, Polynomial.aeval x r = 0 ∧ ∃ i, IsUnit (r.coeff i) := by
    intro c
    induction c using WellFounded.induction (wellFounded_dvdNotUnit (α := O)) with
    | _ c ih =>
    intro q hq0 hqc hqx
    by_cases hu : ∃ i, IsUnit (q.coeff i)
    · exact ⟨q, hqx, hu⟩
    push Not at hu
    have hdvd : Polynomial.C ϖ ∣ q := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have hm : q.coeff i ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 (hu i)
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
      exact hm
    obtain ⟨q₁, rfl⟩ := hdvd
    have hq₁ : q₁ ≠ 0 := by
      rintro rfl
      exact hq0 (mul_zero _)
    have hlc : (Polynomial.C ϖ * q₁).leadingCoeff = ϖ * q₁.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    refine ih q₁.leadingCoeff ?_ q₁ hq₁ rfl ?_
    · refine ⟨Polynomial.leadingCoeff_ne_zero.2 hq₁, ϖ, hϖ.not_isUnit, ?_⟩
      rw [← hqc, hlc, mul_comm]
    · rw [map_mul, Polynomial.aeval_C] at hqx
      exact (mul_eq_zero.1 hqx).resolve_left hϖ0
  obtain ⟨q, hq0, hqx⟩ := hx
  obtain ⟨r, hrx, i, hi⟩ := key _ q hq0 rfl hqx
  let p : Polynomial (integralClosure O L) := r.map (algebraMap O (integralClosure O L))
  have hpx : Polynomial.aeval x p = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    exact hrx
  have hpi : v ((p.coeff i : integralClosure O L) : L) = 1 := by
    rw [Polynomial.coeff_map]
    exact Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.valuation_algebraMap_eq_one_of_isUnit v hv _ hi
  exact Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_aeval_eq_zero_of_natDegree_le v hv p.natDegree p le_rfl x hpx ⟨i, hpi⟩ hxv
