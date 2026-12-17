import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.NewtonPolygonRoots
section

open Polynomial NNReal Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  smul_mem' := fun c x hx => by
    show V.v (c • x) < 1
    rw [smul_eq_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.mem_maximalIdeal_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : O) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V ↔ V.v x < 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_norm_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) :
    ∀ (n : ℕ) (H : O[X]), H.Monic → H.natDegree = n →
      H.map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V)) ≠ X ^ n → ∃ z, H.eval z = 0 ∧ V.v z = 1 := by
  have : Nontrivial O := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'
  intro n
  induction n with
  | zero =>
    intro H hm hd hne
    exfalso; apply hne
    rw [Polynomial.eq_one_of_monic_natDegree_zero hm hd]; simp
  | succ n ih =>
    intro H hm hd hne
    obtain ⟨z, hz⟩ := hAC H hm (by omega)
    by_cases h1 : V.v z = 1
    · exact ⟨z, hz, h1⟩
    have hz1 : V.v z < 1 := lt_of_le_of_ne (V.le_one z) h1
    have hfac : (X - C z) * (H /ₘ (X - C z)) = H :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.2 hz
    have hm1 : (H /ₘ (X - C z)).Monic :=
      Polynomial.Monic.of_mul_monic_left (monic_X_sub_C z) (by rw [hfac]; exact hm)
    have hd1 : (H /ₘ (X - C z)).natDegree = n := by
      have := (monic_X_sub_C z).natDegree_mul hm1
      rw [hfac, hd, natDegree_X_sub_C] at this
      omega
    have hmap : H.map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V)) =
        X * (H /ₘ (X - C z)).map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V)) := by
      conv_lhs => rw [← hfac]
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
        Ideal.Quotient.eq_zero_iff_mem.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.mem_maximalIdeal_iff V z).2 hz1), map_zero, sub_zero]
    have hne1 : (H /ₘ (X - C z)).map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V)) ≠ X ^ n := by
      intro h
      apply hne
      rw [hmap, h, pow_succ, mul_comm]
    obtain ⟨w, hw, hw1⟩ := ih _ hm1 hd1 hne1
    refine ⟨w, ?_, hw1⟩
    rw [← hfac, eval_mul, hw, mul_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.nontrivial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Nontrivial O :=
  CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_of_unit_coeff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (d : ℕ) (g : ℕ → O)
    (hg0 : g 0 = 1) (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d) (hgm : V.v (g m) = 1) :
    ∃ u, ∑ n ∈ range (d + 1), g n * u ^ n = 0 := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.nontrivial V
  set T : O[X] := ∑ n ∈ Ico 1 (d + 1), C (g n) * X ^ (d - n) with hT
  have hTdeg : T.degree < d := by
    refine lt_of_le_of_lt (degree_sum_le _ _) (lt_of_le_of_lt (b := ((d - 1 : ℕ) : WithBot ℕ))
      (Finset.sup_le fun n hn => ?_) (by exact_mod_cast (by omega : d - 1 < d)))
    rw [Finset.mem_Ico] at hn
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact_mod_cast (by omega : d - n ≤ d - 1)
  have hHm : (X ^ d + T).Monic := monic_X_pow_add hTdeg
  have hHd : (X ^ d + T).natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoef : T.coeff (d - m) = g m := by
    rw [hT, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      rw [Finset.mem_Ico] at hn
      rw [if_neg (by omega)]
    · intro h; exfalso; exact h (Finset.mem_Ico.2 ⟨hm1, by omega⟩)
  have hne : (X ^ d + T).map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.valuationMaximalIdeal V)) ≠ X ^ d := by
    intro h
    have := congrArg (fun q => q.coeff (d - m)) h
    simp only [coeff_map, coeff_add, coeff_X_pow, hcoef] at this
    rw [if_neg (by omega), zero_add, if_neg (by omega), Ideal.Quotient.eq_zero_iff_mem,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.mem_maximalIdeal_iff, hgm] at this
    exact lt_irrefl _ this
  obtain ⟨z, hz, hz1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_norm_one V hAC d _ hHm hHd hne
  obtain ⟨u, hu⟩ := V.dvd_of_le 1 z (by rw [hz1, map_one])
  refine ⟨u, ?_⟩
  have hzd : IsUnit (z ^ d) := (isUnit_iff_exists_inv.2 ⟨u, hu.symm⟩).pow d
  refine (hzd.mul_right_eq_zero).1 ?_
  have hev : (X ^ d + T).eval z = ∑ n ∈ range (d + 1), g n * z ^ (d - n) := by
    rw [eval_add, eval_X_pow, hT, eval_finsetSum, Finset.sum_range_succ',
      Finset.sum_Ico_eq_sum_range, hg0]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel, Nat.sub_zero, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [add_comm 1 k]
  rw [Finset.mul_sum, ← hz, hev]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have : z ^ d = z ^ (d - n) * z ^ n := by rw [← pow_add]; congr 1; omega
  rw [this]
  calc z ^ (d - n) * z ^ n * (g n * u ^ n) = g n * z ^ (d - n) * (z * u) ^ n := by ring
    _ = g n * z ^ (d - n) := by rw [← hu, one_pow, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_newton_polygon (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (d : ℕ) (e : ℕ → O) (m : ℕ)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) (hem : V.v (e m) = 1) :
    ∃ t, ∑ n ∈ range (d + 1), e n * t ^ n = 0 ∧
      ∀ n ∈ range (d + 1), V.v (e n) * V.v t ^ n ≤ V.v (e 0) := by
  classical
  by_cases he0 : e 0 = 0
  · refine ⟨0, ?_, fun n hn => ?_⟩
    · rw [Finset.sum_range_succ']
      simp [he0]
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · rw [map_zero, zero_pow hn0.ne', mul_zero]; exact zero_le
  have hε : 0 < V.v (e 0) := pos_iff_ne_zero.2 fun h => he0 (V.eq_zero _ h)
  set ε := V.v (e 0) with hεdef
  set S := (range (d + 1)).filter (fun n => 1 ≤ n ∧ e n ≠ 0) with hS
  have hmS : m ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hm1, fun h => ?_⟩
    rw [h, map_zero] at hem; exact zero_ne_one hem
  let r : ℕ → ℝ≥0 := fun n => (ε / V.v (e n)) ^ ((n : ℝ)⁻¹)
  obtain ⟨k, hkS, hk⟩ := Finset.exists_min_image S r ⟨m, hmS⟩
  have hpow : ∀ n ∈ S, V.v (e n) * r n ^ n = ε := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    have hv : V.v (e n) ≠ 0 := fun h => hn.2.2 (V.eq_zero _ h)
    have h2 := NNReal.rpow_inv_natCast_pow (ε / V.v (e n)) (n := n) (by omega)
    show V.v (e n) * ((ε / V.v (e n)) ^ ((n : ℝ)⁻¹)) ^ n = ε
    rw [h2]
    exact mul_div_cancel₀ ε hv
  have hrk1 : r k ≤ 1 := by
    refine (hk m hmS).trans ?_
    simp only [r]; rw [hem, div_one]
    exact NNReal.rpow_le_one (V.le_one _) (by positivity)
  have hrk0 : 0 < r k := by
    have hkS' := hkS; rw [hS, Finset.mem_filter] at hkS'
    have hv : 0 < V.v (e k) := pos_iff_ne_zero.2 fun h => hkS'.2.2 (V.eq_zero _ h)
    simp only [r]; exact NNReal.rpow_pos (div_pos hε hv)
  obtain ⟨c, hc⟩ := V.exists_val (r k) hrk0 hrk1
  have hbound : ∀ n ∈ range (d + 1), V.v (e n * c ^ n) ≤ ε := by
    intro n hn
    rw [map_mul, map_pow, hc]
    by_cases hn0 : n = 0
    · subst hn0; simp [ε]
    by_cases hen : e n = 0
    · rw [hen, map_zero, zero_mul]; exact zero_le
    have hnS : n ∈ S := by rw [hS, Finset.mem_filter]; exact ⟨hn, by omega, hen⟩
    calc V.v (e n) * r k ^ n ≤ V.v (e n) * r n ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hk n hnS) n) zero_le
      _ = ε := hpow n hnS
  have hg : ∀ n, ∃ g : O, (n ∈ range (d + 1) → e n * c ^ n = e 0 * g) ∧ (n = 0 → g = 1) := by
    intro n
    by_cases hn0 : n = 0
    · exact ⟨1, fun _ => by simp [hn0], fun _ => rfl⟩
    by_cases hn : n ∈ range (d + 1)
    · obtain ⟨g, hg⟩ := V.dvd_of_le _ _ (hbound n hn)
      exact ⟨g, fun _ => hg, fun h => absurd h hn0⟩
    · exact ⟨0, fun h => absurd h hn, fun h => absurd h hn0⟩
  choose g hg using hg
  have hkr : k ∈ range (d + 1) := (Finset.mem_filter.1 hkS).1
  have hgk : V.v (g k) = 1 := by
    have h1 := congrArg V.v ((hg k).1 hkr)
    rw [map_mul, map_mul, map_pow, hc, hpow k hkS] at h1
    exact mul_left_cancel₀ hε.ne' (h1.symm.trans (mul_one ε).symm)
  have hk1 : 1 ≤ k := (Finset.mem_filter.1 hkS).2.1
  have hkd : k ≤ d := by rw [Finset.mem_range] at hkr; omega
  obtain ⟨u, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.exists_root_of_unit_coeff V hAC d g ((hg 0).2 rfl) k hk1 hkd hgk
  refine ⟨c * u, ?_, fun n hn => ?_⟩
  · calc ∑ n ∈ range (d + 1), e n * (c * u) ^ n = ∑ n ∈ range (d + 1), e 0 * (g n * u ^ n) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [mul_pow, ← mul_assoc, (hg n).1 hn, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hu, mul_zero]
  · have hu1 := V.le_one u
    calc V.v (e n) * V.v (c * u) ^ n = V.v (e n * c ^ n) * V.v u ^ n := by
          rw [map_mul, map_mul, map_pow, mul_pow]; ring
      _ ≤ ε * 1 := mul_le_mul (hbound n hn) (pow_le_one₀ zero_le hu1) zero_le zero_le
      _ = ε := mul_one ε

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DistinguishedDivisorConstruction.NewtonPolygonRoots
