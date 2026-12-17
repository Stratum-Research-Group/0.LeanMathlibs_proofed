import Foliation.Curves.GaloisCharts.IntegralityOfPartialSums

universe u

namespace Foliation.Curves.GaloisCharts

open Finset Polynomial

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

@[reducible] noncomputable def valuationSubringAlgebraOfTower (V : ValuationSubring K) : Algebra V L :=
  ((algebraMap K L).comp (algebraMap V K)).toAlgebra

attribute [local instance] valuationSubringAlgebraOfTower

theorem valuationSubringAlgebraOfTower_algebraMap_apply (V : ValuationSubring K) (r : V) :
    algebraMap V L r = algebraMap K L (r : K) := rfl

theorem valuationSubring_isUnit_mk_iff (W : ValuationSubring L) (y : L) (hy : y ∈ W) :
    IsUnit (⟨y, hy⟩ : W) ↔ y ≠ 0 ∧ y⁻¹ ∈ W := by
  rw [ValuationSubring.valuation_eq_one_iff]
  change W.valuation y = 1 ↔ _
  constructor
  · intro h1
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [_root_.map_zero] at h1
      exact zero_ne_one h1
    refine ⟨hy0, ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  · rintro ⟨hy0, hinv⟩
    have hle : W.valuation y ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hy
    have hle' : W.valuation y⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hinv
    refine le_antisymm hle ?_
    calc (1 : W.ValueGroup) = W.valuation (y * y⁻¹) := by rw [mul_inv_cancel₀ hy0, _root_.map_one]
      _ = W.valuation y * W.valuation y⁻¹ := _root_.map_mul _ _ _
      _ ≤ W.valuation y * 1 := by gcongr
      _ = W.valuation y := mul_one _

theorem mem_valuationSubring_of_isIntegral_of_le (V : ValuationSubring K) (W : ValuationSubring L)
    (hVW : ∀ a : K, a ∈ V → algebraMap K L a ∈ W) (b : L) (hb : IsIntegral V b) : b ∈ W := by
  obtain ⟨f, hmon, hf⟩ := hb
  by_contra hbW
  have hv : 1 < W.valuation b := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hbW
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, _root_.map_one,
    one_mul] at hf
  have hpos : (0 : W.ValueGroup) < W.valuation b := zero_lt_one.trans hv
  have hlt : W.valuation (∑ i ∈ range f.natDegree, algebraMap V L (f.coeff i) * b ^ i)
      < W.valuation (b ^ f.natDegree) := by
    refine Valuation.map_sum_lt _ (by rw [_root_.map_pow]; exact pow_ne_zero _ hpos.ne') fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : W.valuation (algebraMap V L (f.coeff i)) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (hVW _ (f.coeff i).2)
    rw [_root_.map_mul, _root_.map_pow, _root_.map_pow]
    calc W.valuation (algebraMap V L (f.coeff i)) * W.valuation b ^ i ≤ 1 * W.valuation b ^ i :=
          (by gcongr)
      _ = W.valuation b ^ i := one_mul _
      _ < W.valuation b ^ f.natDegree := pow_lt_pow_right₀ hv hi
  rw [eq_neg_of_add_eq_zero_right hf, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem valuationSubring_le_of_centre_le [Algebra.IsAlgebraic K L] (V : ValuationSubring K) (W W' : ValuationSubring L)
    (hW : ∀ a : K, a ∈ V ↔ algebraMap K L a ∈ W) (hW' : ∀ a : K, a ∈ V → algebraMap K L a ∈ W')
    (hc : ∀ b : L, IsIntegral V b → b ≠ 0 → b⁻¹ ∈ W → b⁻¹ ∈ W') : W ≤ W' := by
  intro x hxW
  by_cases hx0 : x = 0
  · rw [hx0]; exact W'.zero_mem
  set v := W.valuation with hv_def
  have hvx : v x ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hxW
  obtain ⟨p, hp0, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  set n := p.natDegree with hn
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (range (n + 1))
    (fun i => v (algebraMap K L (p.coeff i))) ⟨0, by simp⟩
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdj : p.coeff j ≠ 0 := by
    intro h0
    apply hp0
    ext i
    rw [coeff_zero]
    by_cases hi : i ≤ n
    · have hle := hjmax i (Finset.mem_range.2 (by omega))
      rw [h0, _root_.map_zero, _root_.map_zero] at hle
      have h00 : v (algebraMap K L (p.coeff i)) = 0 := le_antisymm hle zero_le
      rw [Valuation.zero_iff, _root_.map_eq_zero_iff _ (algebraMap K L).injective] at h00
      exact h00
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hvd : v (algebraMap K L (p.coeff j)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, _root_.map_eq_zero_iff _ (algebraMap K L).injective]; exact hdj
  set c : ℕ → K := fun i => p.coeff i / p.coeff j with hc_def
  have hcW : ∀ i, algebraMap K L (c i) ∈ W := by
    intro i
    by_cases hi : i ≤ n
    · rw [← ValuationSubring.valuation_le_one_iff, hc_def]
      simp only [map_div₀]
      exact div_le_one_of_le₀ (hjmax i (Finset.mem_range.2 (by omega))) zero_le
    · simp [hc_def, coeff_eq_zero_of_natDegree_lt (show n < i by omega)]
  have hcV : ∀ i, c i ∈ V := fun i => (hW _).2 (hcW i)
  set a : ℕ → V := fun i => ⟨c i, hcV i⟩ with ha_def
  have ha : ∀ i, algebraMap V L (a i) = algebraMap K L (c i) := fun i => rfl
  have hrel : ∑ i ∈ range (n + 1), algebraMap V L (a i) * x ^ i = 0 := by
    have : ∑ i ∈ range (n + 1), algebraMap V L (a i) * x ^ i
        = algebraMap K L (p.coeff j)⁻¹ * aeval x p := by
      rw [aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha, Algebra.smul_def]
      show algebraMap K L (p.coeff i / p.coeff j) * x ^ i = _
      rw [div_eq_inv_mul, _root_.map_mul, mul_assoc]
    rw [this, hpx, mul_zero]

  set k := Nat.findGreatest (fun i => v (algebraMap K L (c i)) = 1) n with hk_def
  have hcj : v (algebraMap K L (c j)) = 1 := by
    simp [hc_def, div_self hdj]
  have hkspec : v (algebraMap K L (c k)) = 1 := Nat.findGreatest_spec (P := fun i => v (algebraMap K L (c i)) = 1) hjn hcj
  have hkn : k ≤ n := Nat.findGreatest_le n
  have hgt : ∀ i, k < i → i ≤ n → v (algebraMap K L (c i)) < 1 := by
    intro i hki hin
    exact lt_of_le_of_ne ((ValuationSubring.valuation_le_one_iff _ _).2 (hcW i))
      (Nat.findGreatest_is_greatest hki hin)

  set z := ∑ i ∈ (range (n + 1)).filter (· < k), algebraMap V L (a i) * x ^ ((i : ℤ) - k + (0 : ℕ))
    with hz_def
  have hzint : IsIntegral V z := isIntegral_sum_filter_lt_mul_zpow_of_sum_eq_zero a n k 0 (by omega) x hx0 hrel
  have hxzint : IsIntegral V (x * z) := by
    have := isIntegral_sum_filter_lt_mul_zpow_of_sum_eq_zero a n k 1 le_rfl x hx0 hrel
    convert this using 1
    rw [hz_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← zpow_one_add₀ hx0]
    congr 2
    push_cast
    ring

  have hsplit := Finset.sum_filter_add_sum_filter_not (range (n + 1)) (· < k)
    (fun i => algebraMap V L (a i) * x ^ ((i : ℤ) - k + (0 : ℕ)))
  have hall : ∑ i ∈ range (n + 1), algebraMap V L (a i) * x ^ ((i : ℤ) - k + (0 : ℕ)) = 0 := by
    have hp : ∀ i : ℕ, algebraMap V L (a i) * x ^ ((i : ℤ) - k + (0 : ℕ))
        = algebraMap V L (a i) * x ^ i * x ^ (-(k : ℤ)) := fun i => by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hx0]
      congr 2
      push_cast
      ring
    simp_rw [hp, ← Finset.sum_mul, hrel, zero_mul]
  rw [hall] at hsplit
  set y := ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i < k),
    algebraMap V L (a i) * x ^ ((i : ℤ) - k + (0 : ℕ)) with hy_def
  have hkmem : k ∈ (range (n + 1)).filter (fun i => ¬ i < k) := by
    simp only [Finset.mem_filter, Finset.mem_range, lt_irrefl, not_false_eq_true, and_true]
    omega
  have hvy : v y = 1 := by
    rw [hy_def, ← Finset.add_sum_erase _ _ hkmem]
    have hterm : v (algebraMap V L (a k) * x ^ ((k : ℤ) - k + (0 : ℕ))) = 1 := by
      rw [ha]
      simp [hkspec]
    rw [Valuation.map_add_eq_of_lt_left, hterm]
    rw [hterm]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, not_lt] at hi
    obtain ⟨hik, hin, hki⟩ := hi
    have hexp : ((i : ℤ) - k + (0 : ℕ)) = ((i - k : ℕ) : ℤ) := by push_cast [hki]; ring
    rw [hexp, zpow_natCast, _root_.map_mul, _root_.map_pow, ha]
    calc v (algebraMap K L (c i)) * v x ^ (i - k) ≤ v (algebraMap K L (c i)) * 1 :=
(by gcongr; exact pow_le_one₀ zero_le hvx)
      _ = v (algebraMap K L (c i)) := mul_one _
      _ < 1 := hgt i (lt_of_le_of_ne hki (Ne.symm hik)) (by omega)
  have hzy : z = -y := eq_neg_of_add_eq_zero_left hsplit
  have hvz : v z = 1 := by rw [hzy, Valuation.map_neg, hvy]
  have hz0 : z ≠ 0 := by
    rintro h0; rw [h0, _root_.map_zero] at hvz; exact zero_ne_one hvz
  have hzinv : z⁻¹ ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, ← hv_def, hvz, inv_one]
  have hzinv' : z⁻¹ ∈ W' := hc z hzint hz0 hzinv
  have hxz' : x * z ∈ W' := mem_valuationSubring_of_isIntegral_of_le V W' hW' _ hxzint
  have : x = (x * z) * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  rw [this]
  exact W'.mul_mem _ _ hxz' hzinv'

end Foliation.Curves.GaloisCharts
