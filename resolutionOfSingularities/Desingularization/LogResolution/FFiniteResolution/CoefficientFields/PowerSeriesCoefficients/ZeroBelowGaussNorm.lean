import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ZeroBelowGaussNormCondition
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.WeierstrassPreparationDivision
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace ToricHenselRoots.TaylorRootExistence

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_mul_add_pow_of_taylor (Ψ : ℕ → Ω) (c t : Ω) (φ : ℕ → Ω) (hΨ : ∀ j, w (Ψ j) ≤ 1) (hc : w c < 1) (ht : w t < 1)
    (hφ : ∀ k, ValuationHasSum w (fun j => Ψ j * ((j.choose k : ℕ) : Ω) * c ^ (j - k)) (φ k)) {s : Ω}
    (hs : ValuationHasSum w (fun k => φ k * t ^ k) s) : ValuationHasSum w (fun j => Ψ j * (c + t) ^ j) s := by
  have hρ : max (w c) (w t) < 1 := max_lt hc ht
  have hC : ∀ k, ValuationHasSum w (fun i => Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * t ^ k) (φ k * t ^ k) :=
    fun k => by
      have h := AdicExpansion.valuationHasSum_mul_left w (t ^ k) (hφ k)
      rw [mul_comm (t ^ k) (φ k)] at h
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) h
  have hrow := AdicExpansion.valuationHasSum_triangular_rows w hρ
    (fun i k => Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * t ^ k)
    (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
    (fun i k => by
      by_cases hik : k ≤ i
      · have h1 := hΨ i
        have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
        have h4 : w c ^ (i - k) ≤ max (w c) (w t) ^ (i - k) :=
          pow_le_pow_left₀ zero_le (le_max_left _ _) _
        have h5 : w t ^ k ≤ max (w c) (w t) ^ k := pow_le_pow_left₀ zero_le (le_max_right _ _) _
        simp only [map_mul, map_pow]
        calc w (Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w t ^ k
            ≤ 1 * 1 * max (w c) (w t) ^ (i - k) * max (w c) (w t) ^ k := by gcongr
          _ = max (w c) (w t) ^ i := by rw [one_mul, one_mul, ← pow_add, Nat.sub_add_cancel hik]
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 hik)])
    _ hC hs
  refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) hrow
  show ∑ k ∈ Finset.range (i + 1), Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * t ^ k = Ψ i * (c + t) ^ i
  rw [show c + t = t + c by ring, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem valuation_eq_one_of_valuationHasSum {u : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w u s) (h0 : w (u 0) = 1)
    (h1 : ∀ i, 1 ≤ i → w (u i) < 1) : w s = 1 := by
  obtain ⟨N, hN⟩ := hs 1 one_pos
  have hM := hN (N + 1) (by omega)
  have hlt : w (∑ j ∈ Finset.range N, u (j + 1)) < 1 :=
    w.map_sum_lt one_ne_zero fun j _ => h1 (j + 1) (by omega)
  have hpart : w (∑ j ∈ Finset.range (N + 1), u j) = 1 := by
    rw [Finset.sum_range_succ', Valuation.map_add_eq_of_lt_right _ (h0 ▸ hlt), h0]
  have e : s = (s - ∑ j ∈ Finset.range (N + 1), u j) + ∑ j ∈ Finset.range (N + 1), u j := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (hpart ▸ hM), hpart]

theorem exists_eval_eq_zero_valuation_sub_one_lt_of_monic [IsAlgClosed Ω] : ∀ (n : ℕ) (P : Polynomial Ω), P.natDegree = n → P.Monic →
    w (P.eval 1) < 1 → ∃ s, w (s - 1) < 1 ∧ P.eval s = 0 := by
  intro n
  induction n with
  | zero =>
    intro P hd hP h
    exfalso
    rw [Polynomial.eq_one_of_monic_natDegree_zero hP hd] at h
    simp at h
  | succ n ih =>
    intro P hd hP h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd]; exact_mod_cast Nat.succ_ne_zero n)
    by_cases hlt : w (a - 1) < 1
    · exact ⟨a, hlt, ha⟩
    · have hQe := (mul_divByMonic_eq_iff_isRoot (p := P) (a := a)).2 ha
      set Q := P /ₘ (X - C a) with hQ
      have hQm : Q.Monic := (monic_X_sub_C a).of_mul_monic_left (hQe ▸ hP)
      have hQd : Q.natDegree = n := by
        have := (monic_X_sub_C a).natDegree_mul hQm
        rw [hQe, hd, natDegree_X_sub_C] at this; omega
      have hQ1 : w (Q.eval 1) < 1 := by
        have h2 : w (P.eval 1) = w (1 - a) * w (Q.eval 1) := by
          rw [← hQe, eval_mul, map_mul]; simp
        have h3 : 1 ≤ w (1 - a) := by
          rw [← Valuation.map_neg, neg_sub]; exact not_lt.1 hlt
        by_contra hge
        have : 1 ≤ w (P.eval 1) := by
          rw [h2]; calc (1 : ℝ≥0) = 1 * 1 := by ring
            _ ≤ w (1 - a) * w (Q.eval 1) := by gcongr; exact not_lt.1 hge
        exact absurd h (not_lt.2 this)
      obtain ⟨s, hs, hQs⟩ := ih Q hQd hQm hQ1
      exact ⟨s, hs, by rw [← hQe, eval_mul, hQs, mul_zero]⟩

end ToricHenselRoots.TaylorRootExistence

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ToricHenselRoots.TaylorRootExistence

theorem exists_zero_of_lt_gaussNorm : ExistsZeroOfLtGaussNorm.{u} := by
  intro Ω _ _ w hcpl Ψ c U₀ ψ M φ hΨ hc hU hψ hφ hM hMk hlt
  have hM0 : w M ≠ 0 := fun h => by rw [h] at hlt; exact absurd hlt (not_lt.2 zero_le)
  have hφ1 : ∀ k, w (φ k) ≤ 1 := fun k => AdicExpansion.valuation_le_of_valuationHasSum w (hφ k) fun i => by
    have h1 := hΨ i
    have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
    have h3 : w c ^ (i - k) ≤ 1 := pow_le_one₀ zero_le hc.le
    rw [map_mul, map_mul, map_pow]
    calc w (Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  by_cases hU0 : U₀ = 0
  · exfalso
    subst hU0
    obtain ⟨k, hk⟩ := hMk
    have hψφ : ψ = φ 0 := WeierstrassPreparation.valuationHasSum_unique w hψ (AdicExpansion.valuationHasSum_congr w (fun j => by simp) (hφ 0))
    cases k with
    | zero =>
      rw [pow_zero, mul_one, ← hψφ] at hk
      rw [hk] at hlt; exact lt_irrefl _ hlt
    | succ k =>
      rw [map_zero, zero_pow (Nat.succ_ne_zero k), mul_zero] at hk
      exact hM0 hk.symm
  have hUpos : 0 < w U₀ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hU0)
  have hMne : M ≠ 0 := fun h => hM0 (by rw [h, map_zero])
  let A : Subring Ω := w.integer
  have hAle : ∀ a ∈ A, w a ≤ 1 := fun a ha => ha
  have hAinv : ∀ a ∈ A, w a = 1 → a⁻¹ ∈ A := fun a _ h1 => by
    show w a⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  have hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A :=
    fun f x hf hx => AdicExpansion.valuation_le_of_tendsto w hx fun n => hf n
  let g : ℕ → Ω := fun k => φ k * U₀ ^ k / M
  have hgA : ∀ k, g k ∈ A := fun k => by
    show w (φ k * U₀ ^ k / M) ≤ 1
    rw [map_div₀, map_mul, map_pow]
    exact div_le_one_of_le₀ (hM k) zero_le
  have hgT : Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => w U₀ ^ k / w M) Filter.atTop (nhds 0) := by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hU).div_const (w M)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le) (fun k => ?_)
    show w (φ k * U₀ ^ k / M) ≤ _
    rw [map_div₀, map_mul, map_pow]
    refine div_le_div_of_nonneg_right ?_ zero_le
    calc w (φ k) * w U₀ ^ k ≤ 1 * w U₀ ^ k := by gcongr; exact hφ1 k
      _ = w U₀ ^ k := one_mul _
  have hg1 : ∃ k, w (g k) = 1 := by
    obtain ⟨k, hk⟩ := hMk
    refine ⟨k, ?_⟩
    show w (φ k * U₀ ^ k / M) = 1
    rw [map_div₀, map_mul, map_pow, hk, div_self hM0]
  obtain ⟨uu, PiA, _huA, hu0, hu1, _huT, hPim, hid⟩ := tate_weierstrass_preparation Ω w hcpl A hAle hAinv hAcl g hgA hgT hg1
  set P : Polynomial Ω := PiA.map A.subtype with hP
  have hPm : P.Monic := hPim.map _
  obtain ⟨s1, hs1, hgz1⟩ := hid 1 (by simp)
  have hS1 : ValuationHasSum w (fun k => φ k * U₀ ^ k) (M * (s1 * P.eval 1)) := by
    have h := AdicExpansion.valuationHasSum_mul_left w M hgz1
    exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [g, one_pow, mul_one]; field_simp) h
  have hψe : ψ = M * (s1 * P.eval 1) := WeierstrassPreparation.valuationHasSum_unique w hψ (valuationHasSum_mul_add_pow_of_taylor w Ψ c U₀ φ hΨ hc hU hφ hS1)
  have hs1v : w s1 = 1 := valuation_eq_one_of_valuationHasSum w (AdicExpansion.valuationHasSum_congr w (fun i => by simp) hs1) hu0 hu1
  have hP1 : w (P.eval 1) < 1 := by
    have h : w M * w (P.eval 1) < w M * 1 := by
      rw [mul_one]
      have := hlt
      rw [hψe, map_mul, map_mul, hs1v, one_mul] at this
      exact this
    exact lt_of_mul_lt_mul_left h zero_le
  obtain ⟨s, hs, hPs⟩ := exists_eval_eq_zero_valuation_sub_one_lt_of_monic w _ P rfl hPm hP1
  have hsle : w s ≤ 1 := by
    have e : s = (s - 1) + 1 := by ring
    rw [e]; exact (w.map_add _ _).trans (max_le hs.le (by simp))
  obtain ⟨sU, _hsU, hgz⟩ := hid s hsle
  rw [hPs, mul_zero] at hgz
  have hS : ValuationHasSum w (fun k => φ k * (U₀ * s) ^ k) 0 := by
    have h := AdicExpansion.valuationHasSum_mul_left w M hgz
    rw [mul_zero] at h
    exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [g]; field_simp; ring) h
  have ht : w (U₀ * s) < 1 := by
    rw [map_mul]
    calc w U₀ * w s ≤ w U₀ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hU
  refine ⟨c + U₀ * s, ?_, valuationHasSum_mul_add_pow_of_taylor w Ψ c (U₀ * s) φ hΨ hc ht hφ hS⟩
  rw [show c + U₀ * s - (c + U₀) = U₀ * (s - 1) by ring, map_mul]
  exact mul_lt_of_lt_one_right hUpos hs

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
