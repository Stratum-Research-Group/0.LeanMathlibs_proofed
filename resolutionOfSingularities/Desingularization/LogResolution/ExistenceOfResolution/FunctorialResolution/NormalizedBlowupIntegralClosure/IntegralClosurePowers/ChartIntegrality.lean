import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSubring
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartIntegrality
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

section

variable {A P C : Type u} [CommRing A] [CommRing P] [CommRing C] [Algebra A P]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict (res : P →+* C) : integralClosure A P →+* C :=
  res.comp (integralClosure A P).val.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict_algebraMap (res : P →+* C) (x : A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res (algebraMap A (integralClosure A P) x) = res (algebraMap A P x) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_lift_of_monic_equation (res : P →+* C) (I : Ideal A) (a : A)
    (h6 : ∀ k ∈ I, ∃ c, res (algebraMap A P a) * c = res (algebraMap A P k))
    (h5 : ∀ (c : C) (n m : ℕ) (b : ℕ → C), c ^ m + ∑ i ∈ Finset.range m,
      b (m - i) * res (algebraMap A P a) ^ (n * (m - i)) * c ^ i = 0 → ∃ y, res (algebraMap A P a) ^ n * y = c)
    (d : ℕ) (j : integralClosure A P) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j) :
    ∃ c, res (algebraMap A P a) ^ d * c = res j.1 := by
  set α := res (algebraMap A P a) with hα
  have hmap : Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res) (I.map (algebraMap A (integralClosure A P))) ≤ Ideal.span {α} := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro k hk
    obtain ⟨c, hc⟩ := h6 k hk
    rw [Ideal.mem_comap, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict_algebraMap, Ideal.mem_span_singleton']
    exact ⟨c, by rw [mul_comm]; exact hc⟩
  obtain ⟨n, c, hc, h⟩ := hj
  have hB : ∀ i, ∃ b, b * α ^ (d * i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res (c i) := by
    intro i
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res (c i) ∈
        Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res) ((I.map (algebraMap A (integralClosure A P)) ^ d) ^ i) :=
      Ideal.mem_map_of_mem _ (hc i)
    rw [← pow_mul, Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hmap (d * i) h1
    rw [Ideal.span_singleton_pow] at h2
    exact Ideal.mem_span_singleton'.mp h2
  choose b hb using hB
  have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res) h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.map_monic_equation, map_zero] at this
  refine h5 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureRestrict res j) d n b ?_
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_mem_of_isIntegral (res : P →+* C) (I : Ideal A) (a : A) (ha : a ∈ I)
    (h3 : ∀ c : C, ∃ (e : ℕ) (p : P), res p = res (algebraMap A P a) ^ e * c)
    (h4 : ∀ p : P, res p = 0 → ∃ m : ℕ, algebraMap A P a ^ m * p = 0)
    (z : C) (hz : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a))) z) :
    ∃ (e : ℕ) (j : integralClosure A P), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ e) j ∧
      res j.1 = res (algebraMap A P a) ^ e * z := by
  classical
  set α := res (algebraMap A P a) with hα
  obtain ⟨p, hpm, hp⟩ := hz
  set n := p.natDegree with hn
  have hcoef : ∀ i, ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ α ^ e * (p.coeff i : C) = res (algebraMap A P x) :=
    fun i ↦ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chartSubring_iff (res.comp (algebraMap A P)) I a ha _).mp (p.coeff i).2
  choose e x hx hex using hcoef
  set E := ∑ i ∈ Finset.range n, e i with hE
  have heE : ∀ i < n, e i ≤ E := fun i hi ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)
  set cc : ℕ → C := fun k ↦ (p.coeff (n - k) : C) with hcc
  have hz' : z ^ n + ∑ i ∈ Finset.range n, cc (n - i) * z ^ i = 0 := by
    have h0 := hp
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one, one_mul] at h0
    rw [← h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ n := (Finset.mem_range.mp hi).le
    simp only [hcc, Nat.sub_sub_self hi']
    rfl
  set v : ℕ → A := fun k ↦ if 1 ≤ k ∧ k ≤ n then a ^ (E * (k - 1)) * (x (n - k) * a ^ (E - e (n - k))) else 0
    with hv
  have hvI : ∀ k, v k ∈ I ^ (E * k) := by
    intro k
    simp only [hv]
    split_ifs with hk
    · have hk1 : n - k < n := by omega
      have h1 : x (n - k) * a ^ (E - e (n - k)) ∈ I ^ E := by
        have := Ideal.mul_mem_mul (hx (n - k)) (Ideal.pow_mem_pow ha (E - e (n - k)))
        rwa [← pow_add, Nat.add_sub_cancel' (heE _ hk1)] at this
      have := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha (E * (k - 1))) h1
      rwa [← pow_add, show E * (k - 1) + E = E * k by
        rcases k with _ | k
        · omega
        · simp [Nat.mul_succ]] at this
    · exact Submodule.zero_mem _
  have hvc : ∀ i < n, (α ^ E) ^ (n - i) * cc (n - i) = res (algebraMap A P (v (n - i))) := by
    intro i hi
    have hk : 1 ≤ n - i ∧ n - i ≤ n := by omega
    simp only [hv, if_pos hk, hcc, Nat.sub_sub_self hi.le, map_mul, map_pow]
    have h1 := hex i
    have h2 : α ^ E * (p.coeff i : C) = res (algebraMap A P a) ^ (E - e i) * res (algebraMap A P (x i)) := by
      rw [← h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (heE i hi)]
    rw [← pow_mul, show E * (n - i) = E * (n - i - 1) + E by
      rcases hk with ⟨hk1, -⟩
      obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
      rw [ht]; simp [Nat.mul_succ], pow_add, mul_assoc, h2]
    ring
  have hZ : (α ^ E * z) ^ n + ∑ i ∈ Finset.range n, res (algebraMap A P (v (n - i))) * (α ^ E * z) ^ i = 0 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_equation_eq_scaled (α ^ E) z n cc
    rw [hz', mul_zero] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hvc i (Finset.mem_range.mp hi)]
  by_cases hn0 : n = 0
  · have h10 : (1 : C) = 0 := by simpa [hn0] using hz'
    have : Subsingleton C := subsingleton_of_zero_eq_one h10.symm
    exact ⟨0, 0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegralOverIdeal_of_mem (Submodule.zero_mem _), Subsingleton.elim _ _⟩
  obtain ⟨F, p0, hp0⟩ := h3 (α ^ E * z)
  have hP0 : res (p0 ^ n + ∑ i ∈ Finset.range n,
      algebraMap A P (a ^ (F * (n - i)) * v (n - i)) * p0 ^ i) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.map_monic_equation (c := fun k ↦ algebraMap A P (a ^ (F * k) * v k)), hp0]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_equation_eq_scaled (α ^ F) (α ^ E * z) n (fun k ↦ res (algebraMap A P (v k)))
    rw [hZ, mul_zero] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, ← pow_mul]
    rfl
  obtain ⟨m, hm⟩ := h4 _ hP0
  set a' := algebraMap A P a with ha'
  set u : ℕ → A := fun k ↦ a ^ ((m + F) * k) * v k with hu
  have huI : ∀ k, u k ∈ I ^ ((m + F + E) * k) := by
    intro k
    have := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha ((m + F) * k)) (hvI k)
    rwa [← pow_add, ← add_mul] at this
  have hY : (a' ^ m * p0) ^ n + ∑ i ∈ Finset.range n, algebraMap A P (u (n - i)) * (a' ^ m * p0) ^ i = 0 := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_equation_eq_scaled (a' ^ m) p0 n (fun k ↦ algebraMap A P (a ^ (F * k) * v k))
    have h0 : (a' ^ m) ^ n * (p0 ^ n + ∑ i ∈ Finset.range n,
        algebraMap A P (a ^ (F * (n - i)) * v (n - i)) * p0 ^ i) = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      rw [show (a' ^ m) ^ n = (a' ^ m) ^ t * a' ^ m by rw [ht, pow_succ], mul_assoc, hm, mul_zero]
    rw [h0] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hu, ha', map_mul, map_pow, ← pow_mul]
    ring
  have hint : IsIntegral A (a' ^ m * p0) := by
    refine ⟨X ^ n + ∑ i : Fin n, Polynomial.C (u (n - i)) * X ^ (i : ℕ),
      monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [← hY]
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i ↦ algebraMap A P (u (n - i)) * (a' ^ m * p0) ^ i) n
  refine ⟨m + F + E, ⟨a' ^ m * p0, hint⟩, ⟨n, fun k ↦ algebraMap A (integralClosure A P) (u k), fun k ↦ ?_, ?_⟩, ?_⟩
  · rw [← pow_mul, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (huI k)
  · apply Subtype.ext
    simpa using hY
  · simp only [map_mul, map_pow, hp0, ha']
    ring

end

section

variable {A P C : Type u} [CommRing A] [CommRing P] [CommRing C] [Algebra A P]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_integrality_of_finset (res : P →+* C) (I : Ideal A) (a : A) (ha : a ∈ I)
    (hα : res (algebraMap A P a) ∈ nonZeroDivisors C)
    (h6 : ∀ k ∈ I, ∃ c, res (algebraMap A P a) * c = res (algebraMap A P k))
    (T : Finset C)
    (hT : ∀ z ∈ T, IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a))) z)
    (hgen : ∀ c : C, c ∈ Subring.closure
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring (res.comp (algebraMap A P)) I (res (algebraMap A P a)) : Set C) ∪ T))
    (h3 : ∀ c : C, ∃ (e : ℕ) (p : P), res p = res (algebraMap A P a) ^ e * c)
    (h4 : ∀ p : P, res p = 0 → ∃ m : ℕ, algebraMap A P a ^ m * p = 0)
    (h5 : ∀ (c : C) (n m : ℕ) (b : ℕ → C), c ^ m + ∑ i ∈ Finset.range m,
      b (m - i) * res (algebraMap A P a) ^ (n * (m - i)) * c ^ i = 0 → ∃ y, res (algebraMap A P a) ^ n * y = c) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d ≥ d₀,
      (∀ j : integralClosure A P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j →
        ∃ c, res (algebraMap A P a) ^ d * c = res j.1) ∧
      (∀ c : C, c ∈ Subring.closure (Set.range (fun r : integralClosure A P ↦ res r.1) ∪
        {c' | ∃ j : integralClosure A P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j ∧
          res (algebraMap A P a) ^ d * c' = res j.1})) := by
  classical
  have hz : ∀ z ∈ T, ∃ (e : ℕ) (j : integralClosure A P),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ e) j ∧ res j.1 = res (algebraMap A P a) ^ e * z :=
    fun z hzT ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_mem_of_isIntegral res I a ha h3 h4 z (hT z hzT)
  choose! ee jj hjj using hz
  refine ⟨max 1 (T.sup ee), lt_of_lt_of_le one_pos (le_max_left _ _), fun d hd ↦ ⟨fun j hj ↦
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_lift_of_monic_equation res I a h6 h5 d j hj, ?_⟩⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left _ _) hd
  have heT : ∀ z ∈ T, ee z ≤ d := fun z hzT ↦
    le_trans (Finset.le_sup (f := ee) hzT) (le_trans (le_max_right _ _) hd)
  set α := res (algebraMap A P a) with hαdef
  set cl := Subring.closure (Set.range (fun r : integralClosure A P ↦ res r.1) ∪
    {c' | ∃ j : integralClosure A P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (I.map (algebraMap A (integralClosure A P)) ^ d) j ∧
      α ^ d * c' = res j.1}) with hcl
  have hres : ∀ x : A, res (algebraMap A (integralClosure A P) x).1 = res (algebraMap A P x) := fun x ↦ by
    simp
  have hTcl : (T : Set C) ⊆ cl := by
    intro z hzT
    refine Subring.subset_closure (Or.inr ⟨jj z * algebraMap A (integralClosure A P) a ^ (d - ee z),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegralOverIdeal_mul_pow (hjj z hzT).1 (Ideal.mem_map_of_mem _ ha) (heT z hzT), ?_⟩)
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow, hres, (hjj z hzT).2]
    calc α ^ d * z = α ^ (ee z + (d - ee z)) * z := by rw [Nat.add_sub_cancel' (heT z hzT)]
      _ = _ := by rw [pow_add]; ring
  have hI : ∀ e, ∀ x ∈ I ^ e, ∃ c' ∈ cl, α ^ e * c' = res (algebraMap A P x) := by
    intro e
    induction e with
    | zero =>
      intro x _
      exact ⟨res (algebraMap A P x), Subring.subset_closure (Or.inl ⟨algebraMap A _ x, hres x⟩), by simp⟩
    | succ e ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy k hk
        obtain ⟨cy, hcy, hy'⟩ := ih y hy
        obtain ⟨ck, hck⟩ := h6 k hk
        have hkd : k * a ^ (d - 1) ∈ I ^ d := by
          have := Ideal.mul_mem_mul hk (Ideal.pow_mem_pow ha (d - 1))
          rwa [← pow_succ', Nat.sub_add_cancel hd1] at this
        have hckcl : ck ∈ cl := by
          refine Subring.subset_closure (Or.inr ⟨algebraMap A _ (k * a ^ (d - 1)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegralOverIdeal_of_mem ?_, ?_⟩)
          · rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hkd
          · rw [hres, map_mul, map_mul, map_pow, ← hck, show d = d - 1 + 1 by omega, pow_succ]
            simp only [Nat.add_sub_cancel, hαdef, map_pow]
            ring
        refine ⟨cy * ck, mul_mem hcy hckcl, ?_⟩
        rw [map_mul, map_mul, ← hy', ← hck, pow_succ]
        ring
      · rintro x x' ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
        exact ⟨c1 + c2, add_mem h1 h2, by rw [mul_add, e1, e2, map_add, map_add]⟩
  have hsub : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring (res.comp (algebraMap A P)) I α : Set C) ⊆ cl := by
    intro c hc
    obtain ⟨e, x, hx, hex⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chartSubring_iff (res.comp (algebraMap A P)) I a ha c).mp hc
    obtain ⟨c', hc', he'⟩ := hI e x hx
    have : c = c' := by
      have hαe : α ^ e ∈ nonZeroDivisors C := pow_mem hα e
      rw [← mul_cancel_left_mem_nonZeroDivisors hαe]
      exact hex.trans he'.symm
    rw [this]; exact hc'
  intro c
  exact (Subring.closure_le.mpr (Set.union_subset hsub hTcl)) (hgen c)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartIntegrality
