import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

variable {K : Type*} [Field K]

theorem isIntegral_of_forall_valuationSubring (O : Subring K) (y : K)
    (h : ∀ W : ValuationSubring K, O ≤ W.toSubring → y ∈ W) : IsIntegral O y := by
  have key := iInf_valuationSubring_superset (K := K) (s := (O : Set K))
  rw [Subring.closure_eq] at key
  have : y ∈ (integralClosure O K).toSubring := by
    rw [← key]
    simp only [Subring.mem_iInf]
    rintro ⟨W, hW⟩
    exact h W hW
  exact this

theorem mem_valuationSubring_of_isIntegral (O : Subring K) (V : ValuationSubring K) (hO : O ≤ V.toSubring) {x : K}
    (hx : IsIntegral O x) : x ∈ V := by
  have key := iInf_valuationSubring_superset (K := K) (s := (O : Set K))
  rw [Subring.closure_eq] at key
  have : x ∈ (⨅ V : {V : ValuationSubring K // (O : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [key]; exact hx
  exact (Subring.mem_iInf.mp this) ⟨V, hO⟩

def IsUnitIn (O : Subring K) (a : K) : Prop := a ∈ O ∧ a⁻¹ ∈ O ∧ a ≠ 0

def Dominates (O : Subring K) (V : ValuationSubring K) : Prop :=
  O ≤ V.toSubring ∧ ∀ a ∈ O, a⁻¹ ∉ O → V.valuation a < 1

def HasUnitLinearRelation (O : Subring K) (N : ℕ) : Prop :=
  ∀ e : Fin (N + 1) → K, ∃ a : Fin (N + 1) → K, (∀ i, a i ∈ O) ∧ (∃ j, IsUnitIn O (a j)) ∧ ∑ i, a i * e i = 0

theorem valuation_le_one_of_mem {O : Subring K} {V : ValuationSubring K} (hV : Dominates O V) {a : K} (ha : a ∈ O) : V.valuation a ≤ 1 :=
  (V.valuation_le_one_iff a).mpr (hV.1 ha)

theorem valuation_eq_one_of_isUnitIn {O : Subring K} {V : ValuationSubring K} (hV : Dominates O V) {a : K} (ha : IsUnitIn O a) : V.valuation a = 1 := by
  refine le_antisymm (valuation_le_one_of_mem hV ha.1) (not_lt.mp fun hlt => ?_)
  have h1 : V.valuation a * V.valuation a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha.2.2, map_one]
  have h2 := mul_lt_one_of_lt_of_le hlt (valuation_le_one_of_mem hV ha.2.1)
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem valuation_lt_one_of_not_isUnitIn {O : Subring K} {V : ValuationSubring K} (hV : Dominates O V) {a : K} (ha : a ∈ O) (h : ¬ IsUnitIn O a) :
    V.valuation a < 1 := by
  by_cases h0 : a = 0
  · rw [h0, map_zero]; exact zero_lt_one
  · exact hV.2 a ha (fun hi => h ⟨ha, hi, h0⟩)

theorem exists_linear_relation_with_isUnitIn_coeff {O : Subring K} {N : ℕ} (hN : HasUnitLinearRelation O N) (e : ℕ → K) :
    ∃ a : ℕ → K, (∀ i, a i ∈ O) ∧ (∃ j, j < N + 1 ∧ IsUnitIn O (a j)) ∧ ∑ i ∈ Finset.range (N + 1), a i * e i = 0 := by
  obtain ⟨a, haO, ⟨j, hj⟩, hs⟩ := hN (fun i => e i)
  refine ⟨fun i => if h : i < N + 1 then a ⟨i, h⟩ else 0, ?_, ⟨j, j.2, ?_⟩, ?_⟩
  · intro i
    by_cases h : i < N + 1
    · simp only [h, dif_pos]; exact haO _
    · simp only [h, dif_neg, not_false_eq_true]; exact O.zero_mem
  · simpa [j.2] using hj
  · rw [Finset.sum_range]
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro i _
    show (if h : (i : ℕ) < N + 1 then a ⟨i, h⟩ else 0) * e i = _
    rw [dif_pos i.2]

theorem exists_isIntegral_denominator_of_mem {O : Subring K} {N : ℕ} (hN : HasUnitLinearRelation O N) {V : ValuationSubring K} (hV : Dominates O V) {x : K}
    (hx : x ∈ V) : ∃ b : K, IsIntegral O b ∧ IsIntegral O (x * b) ∧ V.valuation b = 1 := by
  classical
  by_cases hx0 : x = 0
  · exact ⟨1, isIntegral_one, by rw [hx0, zero_mul]; exact isIntegral_zero, map_one _⟩
  obtain ⟨a, haO, ⟨j0, hj0, hU0⟩, hsum⟩ := exists_linear_relation_with_isUnitIn_coeff hN (fun i => x ^ i)
  let S := (Finset.range (N + 1)).filter (fun j => IsUnitIn O (a j))
  have hS : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj0, hU0⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, j = S.max' hS := ⟨_, rfl⟩
  have hjS : j ∈ S := hj ▸ S.max'_mem hS
  have hjlt : j < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
  have hjU : IsUnitIn O (a j) := (Finset.mem_filter.mp hjS).2
  have hbig : ∀ i, j < i → i < N + 1 → ¬ IsUnitIn O (a i) := fun i hji hi hU =>
    absurd (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hU⟩)) (not_le.mpr (hj ▸ hji))
  obtain ⟨m, hm⟩ : ∃ m, N + 1 = j + (m + 1) := ⟨N - j, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ k ∈ Finset.range (m + 1), a (j + k) * x ^ k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ i ∈ Finset.range j, a i * (x⁻¹) ^ (j - i) := ⟨_, rfl⟩
  have h1 : x ^ j * (c + b) = 0 := by
    rw [hm, Finset.sum_range_add] at hsum
    rw [mul_add, hc, hb, Finset.mul_sum, Finset.mul_sum, ← hsum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      have h3 : x ^ j = x ^ i * x ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rw [h3, inv_pow]
      field_simp
    · apply Finset.sum_congr rfl
      intro k _
      rw [pow_add]; ring
  have h2 : b = -c := by
    have := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hx0)
    linear_combination this
  have hW : ∀ W : ValuationSubring K, O ≤ W.toSubring → b ∈ W ∧ x * b ∈ W := by
    intro W hOW
    rcases W.mem_or_inv_mem x with hxW | hxW
    · have hbW : b ∈ W := by
        rw [hb]; exact sum_mem (fun k _ => mul_mem (hOW (haO _)) (pow_mem hxW _))
      exact ⟨hbW, mul_mem hxW hbW⟩
    · constructor
      · rw [h2, hc]; exact neg_mem (sum_mem fun i _ => mul_mem (hOW (haO _)) (pow_mem hxW _))
      · rw [h2, hc, mul_neg, Finset.mul_sum]
        refine neg_mem (sum_mem fun i hi => ?_)
        have hij : i < j := Finset.mem_range.mp hi
        obtain ⟨d, hd⟩ : ∃ d, j - i = d + 1 := ⟨j - i - 1, by omega⟩
        have h4 : x * (a i * x⁻¹ ^ (j - i)) = a i * x⁻¹ ^ d := by
          rw [hd, pow_succ]; field_simp
        rw [h4]
        exact mul_mem (hOW (haO _)) (pow_mem hxW _)
  refine ⟨b, isIntegral_of_forall_valuationSubring O b fun W hW' => (hW W hW').1,
    isIntegral_of_forall_valuationSubring O _ fun W hW' => (hW W hW').2, ?_⟩
  rw [hb, Finset.sum_range_succ']
  have hlt : V.valuation (∑ k ∈ Finset.range m, a (j + (k + 1)) * x ^ (k + 1)) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h5 : V.valuation (a (j + (k + 1))) < 1 := valuation_lt_one_of_not_isUnitIn hV (haO _) (hbig _ (by omega) (by omega))
    have h6 : V.valuation (x ^ (k + 1)) ≤ 1 := (V.valuation_le_one_iff _).mpr (pow_mem hx _)
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h5 h6
  have h7 : V.valuation (a (j + 0) * x ^ 0) = 1 := by
    rw [pow_zero, mul_one, add_zero]; exact valuation_eq_one_of_isUnitIn hV hjU
  rw [Valuation.map_add_eq_of_lt_right _ (h7.symm ▸ hlt), h7]

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation
