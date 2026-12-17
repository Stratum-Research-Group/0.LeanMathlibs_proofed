import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartSubring
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

section

variable {A P C : Type u} [CommRing A] [CommRing P] [CommRing C] [Algebra A P]

abbrev restrictIntegralClosure (res : P →+* C) : integralClosure A P →+* C :=
  res.comp (integralClosure A P).val.toRingHom

theorem restrictIntegralClosure_algebraMap (res : P →+* C) (x : A) :
    restrictIntegralClosure res (algebraMap A (integralClosure A P) x) = res (algebraMap A P x) := by
  rfl

theorem integral_equation_divisible (res : P →+* C) (I : Ideal A) (a : A)
    (h6 : ∀ k ∈ I, ∃ c, res (algebraMap A P a) * c = res (algebraMap A P k))
    (h5 : ∀ (c : C) (n m : ℕ) (b : ℕ → C), c ^ m + ∑ i ∈ Finset.range m,
      b (m - i) * res (algebraMap A P a) ^ (n * (m - i)) * c ^ i = 0 → ∃ y, res (algebraMap A P a) ^ n * y = c)
    (d : ℕ) (j : integralClosure A P) (hj : IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j) :
    ∃ c, res (algebraMap A P a) ^ d * c = res j.1 := by
  have hρ : ∀ x : integralClosure A P, restrictIntegralClosure res x = res x.1 := fun _ => rfl
  have hcomp : (restrictIntegralClosure res).comp (algebraMap A (integralClosure A P)) =
      res.comp (algebraMap A P) := RingHom.ext (restrictIntegralClosure_algebraMap res)
  have hI : I.map (res.comp (algebraMap A P)) ≤ Ideal.span {res (algebraMap A P a)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro k hk
    obtain ⟨c, hc⟩ := h6 k hk
    rw [Ideal.mem_comap, RingHom.comp_apply, Ideal.mem_span_singleton']
    exact ⟨c, by rw [mul_comm]; exact hc⟩
  obtain ⟨m, c', hc', heq⟩ := hj
  have key : ∀ i, ∃ b : C, b * res (algebraMap A P a) ^ (d * i) = res (c' i).1 := by
    intro i
    have h2 := Ideal.mem_map_of_mem (restrictIntegralClosure res) (hc' i)
    rw [← pow_mul, Ideal.map_pow, Ideal.map_map, hcomp] at h2
    have h3 := Ideal.pow_right_mono hI (d * i) h2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h3
    exact h3
  choose b hb using key
  have h7 := congrArg (restrictIntegralClosure res) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h7
  simp only [hρ] at h7
  simp_rw [← hb] at h7
  exact h5 (res j.1) d m b h7

private theorem scale_sum_eq {R : Type*} [CommRing R] (s x : R) (n : ℕ) (u : ℕ → R) :
    s ^ n * (x ^ n + ∑ i ∈ Finset.range n, u i * x ^ i) =
      (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * u i) * (s * x) ^ i := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : s ^ n = s ^ (n - i) * s ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
  rw [hs, mul_pow]
  ring

theorem exists_pow_mul_eq_of_isIntegral_chartSubring (res : P →+* C) (I : Ideal A) (a : A) (ha : a ∈ I)
    (h3 : ∀ c : C, ∃ (e : ℕ) (p : P), res p = res (algebraMap A P a) ^ e * c)
    (h4 : ∀ p : P, res p = 0 → ∃ m : ℕ, algebraMap A P a ^ m * p = 0)
    (z : C) (hz : IsIntegral (chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a))) z) :
    ∃ (e : ℕ) (j : integralClosure A P), IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ e) j ∧
      res j.1 = res (algebraMap A P a) ^ e * z := by
  classical
  rcases subsingleton_or_nontrivial C with hCs | hCn
  · refine ⟨0, 0, isIntegralOverIdeal_of_mem (Submodule.zero_mem _), Subsingleton.elim _ _⟩
  have hψa : (res.comp (algebraMap A P)) a = res (algebraMap A P a) := rfl
  obtain ⟨f₀, hf₀m, hf₀⟩ := hz
  have hfm : (f₀ * X).Monic := hf₀m.mul monic_X
  have hf : (f₀ * X).eval₂ (algebraMap _ C) z = 0 := by rw [eval₂_mul, hf₀, zero_mul]
  obtain ⟨n, hndef⟩ : ∃ n, (f₀ * X).natDegree = n := ⟨_, rfl⟩
  have hn : 1 ≤ n := by rw [← hndef, hf₀m.natDegree_mul monic_X, natDegree_X]; omega
  have hcoef : ∀ i, ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧
      res (algebraMap A P a) ^ e * (((f₀ * X).coeff i : _) : C) = (res.comp (algebraMap A P)) x :=
    fun i => (mem_chartSubring_iff (res.comp (algebraMap A P)) I a ha _).mp ((f₀ * X).coeff i).2
  choose e x hx hex using hcoef
  have hzeq : z ^ n + ∑ i ∈ Finset.range n, algebraMap _ C ((f₀ * X).coeff i) * z ^ i = 0 := by
    have h := hf
    conv_lhs at h => rw [hfm.as_sum]
    rw [hndef] at h
    simpa [eval₂_finsetSum] using h
  obtain ⟨e', p, hp⟩ := h3 (res (algebraMap A P a) ^ (∑ i ∈ Finset.range n, e i) * z)
  obtain ⟨G, hGdef⟩ : ∃ G, e' + ∑ i ∈ Finset.range n, e i = G := ⟨_, rfl⟩
  have hpG : res p = res (algebraMap A P a) ^ G * z := by
    rw [hp, ← mul_assoc, ← pow_add, hGdef]
  have heG : ∀ i < n, e i ≤ G * (n - i) := by
    intro i hi
    have h1 : e i ≤ ∑ i ∈ Finset.range n, e i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_range.mpr hi)
    have h2 : G ≤ G * (n - i) := Nat.le_mul_of_pos_right G (by omega)
    omega
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ → A, q = fun i => a ^ (G * (n - i) - e i) * x i := ⟨_, rfl⟩
  have hq : ∀ i < n, res (algebraMap A P (q i)) =
      res (algebraMap A P a) ^ (G * (n - i)) * (((f₀ * X).coeff i : _) : C) := by
    intro i hi
    have h := hex i
    rw [RingHom.comp_apply] at h
    rw [hqdef, map_mul, map_mul, map_pow, map_pow, ← h, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (heG i hi)]
  have hqmem : ∀ i ≤ n, q i ∈ I ^ (G * (n - i)) := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha (G * (n - i) - e i)) (hx i)
      rw [← pow_add, Nat.sub_add_cancel (heG i h)] at hm
      rw [hqdef]; exact hm
    · have h0 : n - i = 0 := by omega
      rw [h0, mul_zero, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  have hCeq : res p ^ n + ∑ i ∈ Finset.range n, res (algebraMap A P (q i)) * res p ^ i = 0 := by
    have hs := scale_sum_eq (res (algebraMap A P a) ^ G) z n (fun i => algebraMap _ C ((f₀ * X).coeff i))
    rw [hzeq, mul_zero] at hs
    rw [hpG, hs]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hq i (Finset.mem_range.mp hi), ← pow_mul]
    rfl
  have hPres : res (p ^ n + ∑ i ∈ Finset.range n, algebraMap A P (q i) * p ^ i) = 0 := by
    simp only [map_add, map_sum, map_mul, map_pow]; exact hCeq
  obtain ⟨M, hM⟩ := h4 _ hPres
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → A, u = fun i => a ^ (M * (n - i)) * q i := ⟨_, rfl⟩
  have hPeq : (algebraMap A P a ^ M * p) ^ n +
      ∑ i ∈ Finset.range n, algebraMap A P (u i) * (algebraMap A P a ^ M * p) ^ i = 0 := by
    have hs := scale_sum_eq (algebraMap A P a ^ M) p n (fun i => algebraMap A P (q i))
    have hpow : (algebraMap A P a ^ M) ^ n = (algebraMap A P a ^ M) ^ (n - 1) * algebraMap A P a ^ M := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow, mul_assoc, hM, mul_zero] at hs
    rw [hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hudef, map_mul, map_pow, ← pow_mul]
  have hint : IsIntegral A (algebraMap A P a ^ M * p) := by
    refine ⟨X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (u i) * X ^ i, ?_, ?_⟩
    · apply monic_X_pow_add
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : k ≠ i := by have := Finset.mem_range.mp hi; omega
      rw [coeff_C_mul_X_pow, if_neg hik]
    · simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
      exact hPeq
  refine ⟨M + G, ⟨algebraMap A P a ^ M * p, hint⟩, ?_, ?_⟩
  · refine ⟨n, fun k => if k ≤ n then algebraMap A (integralClosure A P) (u (n - k)) else 0, ?_, ?_⟩
    · intro k
      dsimp only
      split_ifs with hk
      · rw [← pow_mul, ← Ideal.map_pow]
        apply Ideal.mem_map_of_mem
        have h1 := hqmem (n - k) (Nat.sub_le n k)
        have h2 := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha (M * (n - (n - k)))) h1
        rw [← pow_add, Nat.sub_sub_self hk, ← add_mul] at h2
        simp only [hudef, Nat.sub_sub_self hk]; exact h2
      · exact Submodule.zero_mem _
    · have hsum : ∀ i ∈ Finset.range n,
          (if n - i ≤ n then algebraMap A (integralClosure A P) (u (n - (n - i))) else 0) *
            (⟨algebraMap A P a ^ M * p, hint⟩ : integralClosure A P) ^ i =
          algebraMap A (integralClosure A P) (u i) * ⟨algebraMap A P a ^ M * p, hint⟩ ^ i := by
        intro i hi
        rw [if_pos (Nat.sub_le n i), Nat.sub_sub_self (Finset.mem_range.mp hi).le]
      rw [Finset.sum_congr rfl hsum]
      apply Subtype.ext
      simpa using hPeq
  · show res (algebraMap A P a ^ M * p) = res (algebraMap A P a) ^ (M + G) * z
    rw [map_mul, map_pow, hpG, pow_add, mul_assoc]

end

section

variable {A P C : Type u} [CommRing A] [CommRing P] [CommRing C] [Algebra A P]

theorem integral_over_chartSubring_of_generators (res : P →+* C) (I : Ideal A) (a : A) (ha : a ∈ I)
    (hα : res (algebraMap A P a) ∈ nonZeroDivisors C)
    (h6 : ∀ k ∈ I, ∃ c, res (algebraMap A P a) * c = res (algebraMap A P k))
    (T : Finset C)
    (hT : ∀ z ∈ T, IsIntegral (chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a))) z)
    (hgen : ∀ c : C, c ∈ Subring.closure
      ((chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a)) : Set C) ∪ T))
    (h3 : ∀ c : C, ∃ (e : ℕ) (p : P), res p = res (algebraMap A P a) ^ e * c)
    (h4 : ∀ p : P, res p = 0 → ∃ m : ℕ, algebraMap A P a ^ m * p = 0)
    (h5 : ∀ (c : C) (n m : ℕ) (b : ℕ → C), c ^ m + ∑ i ∈ Finset.range m,
      b (m - i) * res (algebraMap A P a) ^ (n * (m - i)) * c ^ i = 0 → ∃ y, res (algebraMap A P a) ^ n * y = c) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀,
      (∀ j : integralClosure A P, IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j →
        ∃ c, res (algebraMap A P a) ^ d * c = res j.1) ∧
      (∀ c : C, c ∈ Subring.closure (Set.range (fun r : integralClosure A P ↦ res r.1) ∪
        {c' | ∃ j : integralClosure A P, IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j ∧
          res (algebraMap A P a) ^ d * c' = res j.1})) := by
  classical
  have hTz : ∀ z ∈ T, ∃ (e : ℕ) (j : integralClosure A P),
      IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ e) j ∧
        res j.1 = res (algebraMap A P a) ^ e * z :=
    fun z hz => exists_pow_mul_eq_of_isIntegral_chartSubring res I a ha h3 h4 z (hT z hz)
  choose! eT jT hjT hresT using hTz
  refine ⟨T.sup eT + 1, Nat.succ_pos _, fun d hd =>
    ⟨fun j hj => integral_equation_divisible res I a h6 h5 d j hj, ?_⟩⟩
  have hd1 : 1 ≤ d := le_trans (Nat.le_add_left 1 _) hd
  set S : Subring C := Subring.closure (Set.range (fun r : integralClosure A P ↦ res r.1) ∪
    {c' | ∃ j : integralClosure A P, IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j ∧
      res (algebraMap A P a) ^ d * c' = res j.1}) with hS
  have hφa : res ((algebraMap A (integralClosure A P) a : integralClosure A P) : P) =
      res (algebraMap A P a) := restrictIntegralClosure_algebraMap res a
  have hrange : ∀ r : A, res (algebraMap A P r) ∈ S := fun r =>
    Subring.subset_closure (Set.mem_union_left _ ⟨algebraMap A (integralClosure A P) r, rfl⟩)
  have hone : ∀ y ∈ I, ∀ c : C, res (algebraMap A P a) * c = res (algebraMap A P y) → c ∈ S := by
    intro y hy c hc
    apply Subring.subset_closure
    refine Set.mem_union_right _ ⟨algebraMap A (integralClosure A P) (a ^ (d - 1) * y), ?_, ?_⟩
    · apply isIntegralOverIdeal_of_mem
      rw [← Ideal.map_pow]
      apply Ideal.mem_map_of_mem
      have hm := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha (d - 1)) hy
      rwa [← pow_succ, Nat.sub_add_cancel hd1] at hm
    · show res (algebraMap A P a) ^ d * c = res (algebraMap A P (a ^ (d - 1) * y))
      rw [map_mul, map_mul, map_pow, map_pow, ← hc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd1]
  have hpowI : ∀ e, ∀ x ∈ I ^ e, ∃ c ∈ S, res (algebraMap A P a) ^ e * c = res (algebraMap A P x) := by
    intro e
    induction e with
    | zero => exact fun x _ => ⟨res (algebraMap A P x), hrange x, by rw [pow_zero, one_mul]⟩
    | succ e ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy w hw
        obtain ⟨c1, hc1S, hc1⟩ := ih y hy
        obtain ⟨c2, hc2⟩ := h6 w hw
        refine ⟨c1 * c2, S.mul_mem hc1S (hone w hw c2 hc2), ?_⟩
        rw [map_mul, map_mul, ← hc1, ← hc2, pow_succ]
        ring
      · rintro y w ⟨c1, hc1S, hc1⟩ ⟨c2, hc2S, hc2⟩
        exact ⟨c1 + c2, S.add_mem hc1S hc2S, by rw [map_add, map_add, ← hc1, ← hc2, mul_add]⟩
  have hR0 : ∀ c ∈ chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a)), c ∈ S := by
    intro c hc
    obtain ⟨e, x, hx, hcx⟩ := (mem_chartSubring_iff (res.comp (algebraMap A P)) I a ha c).mp hc
    obtain ⟨c', hc'S, hc'⟩ := hpowI e x hx
    have h0 : res (algebraMap A P a) ^ e * (c - c') = 0 := by
      rw [mul_sub, hc']
      exact sub_eq_zero.mpr hcx
    have hce : c - c' = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hα e)).mp h0
    rw [sub_eq_zero.mp hce]
    exact hc'S
  have hTS : ∀ z ∈ T, z ∈ S := by
    intro z hz
    have hle : eT z ≤ d := le_trans (Finset.le_sup hz) (le_trans (Nat.le_succ _) hd)
    apply Subring.subset_closure
    refine Set.mem_union_right _ ⟨jT z * algebraMap A (integralClosure A P) a ^ (d - eT z), ?_, ?_⟩
    · exact isIntegralOverIdeal_mul_pow (hjT z hz) (Ideal.mem_map_of_mem _ ha) hle
    · show res (algebraMap A P a) ^ d * z = res ((jT z * algebraMap A (integralClosure A P) a ^ (d - eT z) : integralClosure A P) : P)
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow, hφa, hresT z hz]
      conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
  intro c
  have hle : Subring.closure
      ((chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a)) : Set C) ∪ (T : Set C)) ≤ S :=
    Subring.closure_le.mpr (Set.union_subset (fun c hc => hR0 c hc) (fun z hz => hTS z (Finset.mem_coe.mp hz)))
  exact hle (hgen c)

end

end Desingularization.FunctorialResolution.IntegralClosurePowers
