import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.EssentialFiniteness
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas NNReal IsDiscreteValuationRing

universe w

namespace SeminormAtPrime

noncomputable def halfPow (n : ℕ∞) : ℝ≥0 := ENat.recTopCoe (0 : ℝ≥0) (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) n

lemma halfPow_top : halfPow ⊤ = 0 := by simp [halfPow]

lemma halfPow_coe (k : ℕ) : halfPow k = (1 / 2 : ℝ≥0) ^ k := by simp [halfPow]

lemma half_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num

lemma half_lt_one : (1 / 2 : ℝ≥0) < 1 := by
  rw [← NNReal.coe_lt_coe]; norm_num

lemma halfPow_add (a b : ℕ∞) : halfPow (a + b) = halfPow a * halfPow b := by
  cases a using ENat.recTopCoe with
  | top => simp [halfPow_top]
  | coe k =>
    cases b using ENat.recTopCoe with
    | top => simp [halfPow_top]
    | coe m => rw [← ENat.natCast_add, halfPow_coe, halfPow_coe, halfPow_coe, pow_add]

lemma halfPow_le_halfPow_iff (a b : ℕ∞) : halfPow a ≤ halfPow b ↔ b ≤ a := by
  cases a using ENat.recTopCoe with
  | top => simp [halfPow_top]
  | coe k =>
    cases b using ENat.recTopCoe with
    | top =>
      simp only [halfPow_top, halfPow_coe, top_le_iff, ENat.natCast_ne_top, iff_false, not_le]
      exact pow_pos half_pos k
    | coe m =>
      rw [halfPow_coe, halfPow_coe, pow_le_pow_iff_right_of_lt_one₀ half_pos half_lt_one, Nat.cast_le]

lemma halfPow_zero : halfPow 0 = 1 := by simpa using halfPow_coe 0

lemma halfPow_le_one (a : ℕ∞) : halfPow a ≤ 1 := by
  rw [← halfPow_zero, halfPow_le_halfPow_iff]; simp

lemma halfPow_eq_zero_iff (a : ℕ∞) : halfPow a = 0 ↔ a = ⊤ := by
  cases a using ENat.recTopCoe with
  | top => simp [halfPow_top]
  | coe k => simp only [halfPow_coe, ENat.natCast_ne_top, iff_false]; exact (pow_pos half_pos k).ne'

lemma halfPow_eq_one_iff (a : ℕ∞) : halfPow a = 1 ↔ a = 0 := by
  constructor
  · intro h
    have := (halfPow_le_halfPow_iff 0 a).1 (by rw [h, halfPow_zero])
    exact le_antisymm this (by simp)
  · rintro rfl; exact halfPow_zero

section
variable {C : Type w} [CommRing C] [IsDomain C] (q : Ideal C) [q.IsPrime]
  [IsDiscreteValuationRing (Localization.AtPrime q)]

noncomputable def seminormAtPrime (c : C) : ℝ≥0 :=
  halfPow (addVal (Localization.AtPrime q) (algebraMap C (Localization.AtPrime q) c))

lemma seminormAtPrime_mul (a b : C) : seminormAtPrime q (a * b) = seminormAtPrime q a * seminormAtPrime q b := by
  simp only [seminormAtPrime, map_mul, addVal_mul, halfPow_add]

lemma seminormAtPrime_add_le (a b : C) : seminormAtPrime q (a + b) ≤ max (seminormAtPrime q a) (seminormAtPrime q b) := by
  have h := addVal_add (R := Localization.AtPrime q)
    (a := algebraMap C (Localization.AtPrime q) a) (b := algebraMap C (Localization.AtPrime q) b)
  simp only [seminormAtPrime, map_add]
  refine le_trans ((halfPow_le_halfPow_iff _ _).2 h) ?_
  rcases le_total (addVal (Localization.AtPrime q) (algebraMap C (Localization.AtPrime q) a))
    (addVal (Localization.AtPrime q) (algebraMap C (Localization.AtPrime q) b)) with hab | hab
  · rw [min_eq_left hab]; exact le_max_left _ _
  · rw [min_eq_right hab]; exact le_max_right _ _

lemma seminormAtPrime_zero : seminormAtPrime q 0 = 0 := by
  have h : seminormAtPrime q ((0 : C) + 0) = 0 := by simp [seminormAtPrime, halfPow_top]
  simpa only [add_zero] using h

lemma seminormAtPrime_one : seminormAtPrime q 1 = 1 := by
  have h : seminormAtPrime q ((1 : C) * 1) = 1 := by simp [seminormAtPrime, halfPow_zero]
  simpa only [mul_one] using h

lemma seminormAtPrime_le_one (c : C) : seminormAtPrime q c ≤ 1 := halfPow_le_one _

lemma seminormAtPrime_eq_zero_iff (c : C) : seminormAtPrime q c = 0 ↔ c = 0 := by
  rw [seminormAtPrime, halfPow_eq_zero_iff, addVal_eq_top_iff]
  constructor
  · intro h
    exact IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
      (h.trans (map_zero _).symm)
  · rintro rfl; exact map_zero _

lemma seminormAtPrime_of_isUnit {c : C} (hc : IsUnit c) : seminormAtPrime q c = 1 := by
  rw [seminormAtPrime, halfPow_eq_one_iff, addVal_eq_zero_iff]; exact hc.map _

lemma seminormAtPrime_lt_one_of_mem {c : C} (hc : c ∈ q) : seminormAtPrime q c < 1 := by
  refine lt_of_le_of_ne (seminormAtPrime_le_one q c) fun h => ?_
  rw [seminormAtPrime, halfPow_eq_one_iff, addVal_eq_zero_iff] at h
  have hm := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q c).2 hc
  exact (IsLocalRing.mem_maximalIdeal _).1 hm h

lemma seminormAtPrime_le_iff_dvd (d f : C) : seminormAtPrime q d ≤ seminormAtPrime q f ↔
    algebraMap C (Localization.AtPrime q) f ∣ algebraMap C (Localization.AtPrime q) d := by
  rw [seminormAtPrime, seminormAtPrime, halfPow_le_halfPow_iff, addVal_le_iff_dvd]

end

end SeminormAtPrime

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
