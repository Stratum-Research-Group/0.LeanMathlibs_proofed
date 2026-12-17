import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ChartTransitions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.PowerSeriesPartialDerivatives
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.FirstOrderTruncation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPowerSeries NNReal

namespace LeadingVariableDivision

section
variable {n : ℕ} {R : Type*} [CommRing R]

noncomputable def divXOfLeadingVar (f : MvPowerSeries (Fin n) R) (m : Fin n) : MvPowerSeries (Fin n) R :=
  fun I => if ∀ l < m, I l = 0 then coeff (I + Finsupp.single m 1) f else 0

lemma coeff_divXOfLeadingVar (f : MvPowerSeries (Fin n) R) (m : Fin n) (I : Fin n →₀ ℕ) :
    coeff I (divXOfLeadingVar f m) = if ∀ l < m, I l = 0 then coeff (I + Finsupp.single m 1) f else 0 := rfl

lemma eq_sum_X_mul_divXOfLeadingVar (f : MvPowerSeries (Fin n) R) (hf : constantCoeff f = 0) :
    f = ∑ m, X m * divXOfLeadingVar f m := by
  classical
  ext J
  rw [map_sum]
  simp only [X_def, coeff_monomial_mul, one_mul, coeff_divXOfLeadingVar]
  by_cases hJ : J = 0
  · subst hJ
    rw [coeff_zero_eq_constantCoeff_apply, hf]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [if_neg]
    rw [Finsupp.single_le_iff]
    simp
  · have hne : J.support.Nonempty := Finsupp.support_nonempty_iff.mpr hJ
    set m0 := J.support.min' hne with hm0
    have hm0s : m0 ∈ J.support := Finset.min'_mem _ _
    have hm0J : J m0 ≠ 0 := Finsupp.mem_support_iff.mp hm0s
    rw [Finset.sum_eq_single m0]
    · have hle : Finsupp.single m0 1 ≤ J := by
        rw [Finsupp.single_le_iff]; omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro l hl
      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt hl), Nat.sub_zero]
      by_contra hc
      have := Finset.min'_le J.support l (Finsupp.mem_support_iff.mpr hc)
      rw [← hm0] at this
      exact absurd hl (not_lt.mpr this)
    · intro m _ hm
      by_cases hle : Finsupp.single m 1 ≤ J
      · rw [if_pos hle, if_neg]
        intro hall
        have hmJ : m ∈ J.support := by
          rw [Finsupp.mem_support_iff]; rw [Finsupp.single_le_iff] at hle; omega
        have h1 : m0 ≤ m := Finset.min'_le _ _ hmJ
        have h2 : m0 < m := lt_of_le_of_ne h1 (Ne.symm hm)
        have := hall m0 h2
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_gt h2), Nat.sub_zero] at this
        exact hm0J this
      · rw [if_neg hle]
    · intro h; exact absurd (Finset.mem_univ m0) h

lemma eq_sum_X_mul_X_mul_divXOfLeadingVar (H : MvPowerSeries (Fin n) R) (h0 : constantCoeff H = 0)
    (h1 : ∀ l, coeff (Finsupp.single l 1) H = 0) :
    H = ∑ m, ∑ k, X m * X k * divXOfLeadingVar (divXOfLeadingVar H m) k := by
  conv_lhs => rw [eq_sum_X_mul_divXOfLeadingVar H h0]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hq : constantCoeff (divXOfLeadingVar H m) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_divXOfLeadingVar, if_pos (by simp), zero_add, h1]
  conv_lhs => rw [eq_sum_X_mul_divXOfLeadingVar (divXOfLeadingVar H m) hq]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end

section
variable {n : ℕ} {S : Type*} [CommRing S]

lemma mul_derivation_prod_pow_eq (D : Derivation ℤ S S) (t : Fin n → S) (a : Fin n → ℕ) (l : Fin n) (ν : S)
    (hD : ∀ m, D (t m) = if l = m then 1 else 0) (hν : a l = 0 ∨ ν = t l) :
    ν * D (∏ m, t m ^ a m) = (a l : S) * ∏ m, t m ^ a m := by
  classical
  have hm' : ∀ m, ν * D (t m ^ a m) = if l = m then (a l : S) * t m ^ a m else 0 := by
    intro m
    rw [Derivation.leibniz_pow, hD]
    by_cases hlm : l = m
    · subst hlm
      rw [if_pos rfl, if_pos rfl]
      rcases hν with h | h
      · simp [h]
      · rw [h]
        rcases Nat.eq_zero_or_pos (a l) with h0 | h0
        · simp [h0]
        · obtain ⟨k, hk⟩ : ∃ k, a l = k + 1 := ⟨a l - 1, by omega⟩
          rw [hk]; simp [smul_eq_mul, pow_succ]; ring
    · rw [if_neg hlm, if_neg hlm]; simp
  have key : ∀ s : Finset (Fin n), ν * D (∏ m ∈ s, t m ^ a m) =
      (if l ∈ s then (a l : S) else 0) * ∏ m ∈ s, t m ^ a m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have e1 : ν * (t m ^ a m * D (∏ m ∈ s, t m ^ a m) + (∏ m ∈ s, t m ^ a m) * D (t m ^ a m)) =
          t m ^ a m * (ν * D (∏ m ∈ s, t m ^ a m)) + (∏ m ∈ s, t m ^ a m) * (ν * D (t m ^ a m)) := by
        ring
      rw [e1, ih, hm' m]
      by_cases hlm : l = m
      · subst hlm
        simp [hm]; ring
      · simp only [Finset.mem_insert, hlm, false_or, if_false]
        split_ifs <;> ring
  simpa using key Finset.univ

end

end LeadingVariableDivision

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
