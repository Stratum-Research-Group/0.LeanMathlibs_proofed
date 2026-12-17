import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Choose.Sum

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct

open MvPowerSeries Finsupp

variable {K : Type*} [CommRing K] {n : ℕ}

noncomputable abbrev finsuppOfFun (a : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm a

theorem finsuppOfFun_apply (a : Fin n → ℕ) (i : Fin n) : finsuppOfFun a i = a i := by simp [finsuppOfFun]

noncomputable def prodOneAddXPow (K : Type*) [CommRing K] (a : Fin n → ℕ) : MvPowerSeries (Fin n) K :=
  ∏ i, (1 + X i) ^ a i

theorem coeff_one_add_X_pow_mul (i : Fin n) (k : ℕ) (Q : MvPowerSeries (Fin n) K) (b : Fin n →₀ ℕ) :
    coeff b ((1 + X i) ^ k * Q) = ∑ m ∈ Finset.range (k + 1),
      (if single i m ≤ b then (k.choose m : K) * coeff (b - single i m) Q else 0) := by
  rw [add_comm, add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, X_pow_eq, mul_assoc, coeff_monomial_mul, one_mul]
  split_ifs
  · rw [← map_natCast (C (σ := Fin n) (R := K)), coeff_C_mul]
  · rfl

theorem coeff_prod_one_add_X_pow_le_and_eq_one (a : Fin n → ℕ) (s : Finset (Fin n)) :
    (∀ b, coeff b (∏ i ∈ s, ((1 : MvPowerSeries (Fin n) K) + X i) ^ a i) ≠ 0 →
        b ≤ ∑ i ∈ s, single i (a i)) ∧
      coeff (∑ i ∈ s, single i (a i)) (∏ i ∈ s, ((1 : MvPowerSeries (Fin n) K) + X i) ^ a i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨fun b hb => ?_, by simp [coeff_one]⟩
    rw [coeff_one] at hb
    split_ifs at hb with h
    · exact h.le
    · exact absurd rfl hb
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ⟨fun b hb => ?_, ?_⟩
    · rw [coeff_one_add_X_pow_mul] at hb
      obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      split_ifs at hne with hle
      · have h1 := ih.1 _ (right_ne_zero_of_mul hne)
        have hm' : m ≤ a i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        calc b = (b - single i m) + single i m := (tsub_add_cancel_of_le hle).symm
          _ ≤ (∑ j ∈ s, single j (a j)) + single i (a i) :=
            add_le_add h1 (Finsupp.single_le_single.mpr hm')
          _ = single i (a i) + ∑ j ∈ s, single j (a j) := add_comm _ _
      · exact absurd rfl hne
    · rw [coeff_one_add_X_pow_mul, Finset.sum_eq_single (a i)]
      · rw [if_pos (le_add_right le_rfl), add_tsub_cancel_left, ih.2, Nat.choose_self, Nat.cast_one,
          mul_one]
      · intro m hm hma
        split_ifs with hle
        · have hm' : m ≤ a i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hlt : m < a i := lt_of_le_of_ne hm' hma
          by_contra hc
          have h1 := ih.1 _ (right_ne_zero_of_mul hc)
          have hs0 : (∑ j ∈ s, single j (a j)) i = 0 := by
            rw [Finsupp.finsetSum_apply]
            exact Finset.sum_eq_zero fun j hj => by
              rw [single_apply, if_neg (fun h : j = i => hi (h ▸ hj))]
          have := h1 i
          rw [tsub_apply, Finsupp.add_apply, single_eq_same, hs0, single_eq_same] at this
          omega
        · rfl
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem sum_single_eq_finsuppOfFun (a : Fin n → ℕ) : ∑ i, single i (a i) = finsuppOfFun a := by
  ext i
  rw [Finsupp.finsetSum_apply, finsuppOfFun_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [single_apply, if_neg hj]
  · simp

theorem le_finsuppOfFun_of_coeff_prodOneAddXPow_ne_zero (a : Fin n → ℕ) (b : Fin n →₀ ℕ) (hb : coeff b (prodOneAddXPow K a) ≠ 0) : b ≤ finsuppOfFun a := by
  rw [← sum_single_eq_finsuppOfFun]
  exact (coeff_prod_one_add_X_pow_le_and_eq_one a Finset.univ).1 b hb

theorem coeff_finsuppOfFun_prodOneAddXPow (a : Fin n → ℕ) : coeff (finsuppOfFun a) (prodOneAddXPow K a) = 1 := by
  rw [← sum_single_eq_finsuppOfFun]
  exact (coeff_prod_one_add_X_pow_le_and_eq_one a Finset.univ).2

set_option maxHeartbeats 1600000 in
theorem eq_zero_of_sum_prodOneAddXPow_mul_eq_zero (T : Finset (Fin n)) (F : (Fin n → ℕ) → MvPowerSeries (Fin n) K) :
    ∀ (E : Finset (Fin n → ℕ)), (∀ a ∈ E, ∀ i, a i ≠ 0 → i ∈ T) →
    (∀ a ∈ E, ∀ I : Fin n →₀ ℕ, (∃ i ∈ T, I i ≠ 0) → coeff I (F a) = 0) →
    ∑ a ∈ E, prodOneAddXPow K a * F a = 0 → ∀ a ∈ E, F a = 0 := by
  classical
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
  intro hE hF h0 a ha
  obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image E (fun a => ∑ i, a i) ⟨a, ha⟩
  have hF0 : F a0 = 0 := by
    refine MvPowerSeries.ext fun I => ?_
    rw [map_zero]
    by_cases hI : ∃ i ∈ T, I i ≠ 0
    · exact hF a0 ha0 I hI
    push Not at hI
    have key : ∀ b ∈ E, ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (I + finsuppOfFun a0),
        coeff q.1 (prodOneAddXPow K b) * coeff q.2 (F b) ≠ 0 → q.1 = finsuppOfFun a0 ∧ q.2 = I ∧ b = a0 := by
      intro b hb q hq hne
      have h1 := le_finsuppOfFun_of_coeff_prodOneAddXPow_ne_zero b q.1 (left_ne_zero_of_mul hne)
      have h2 : ∀ i ∈ T, q.2 i = 0 := fun i hi =>
        by_contra fun hc => right_ne_zero_of_mul hne (hF b hb q.2 ⟨i, hi, hc⟩)
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      have hq1 : q.1 = finsuppOfFun a0 := by
        ext i
        have e := DFunLike.congr_fun hq' i
        simp only [Finsupp.add_apply, finsuppOfFun_apply] at e ⊢
        by_cases hi : i ∈ T
        · rw [h2 i hi, hI i hi] at e
          omega
        · have hb0 : b i = 0 := by_contra fun hc => hi (hE b hb i hc)
          have ha00 : a0 i = 0 := by_contra fun hc => hi (hE a0 ha0 i hc)
          have := h1 i
          rw [finsuppOfFun_apply] at this
          omega
      have hq2 : q.2 = I := by
        ext i
        have e := DFunLike.congr_fun hq' i
        have e1 := DFunLike.congr_fun hq1 i
        simp only [Finsupp.add_apply, finsuppOfFun_apply] at e e1
        omega
      refine ⟨hq1, hq2, ?_⟩
      have hle : ∀ i, a0 i ≤ b i := fun i => by
        have := h1 i
        rwa [hq1, finsuppOfFun_apply, finsuppOfFun_apply] at this
      have hs := hmax b hb
      funext i
      exact ((Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp
        (le_antisymm (Finset.sum_le_sum fun i _ => hle i) hs) i (Finset.mem_univ i)).symm
    let C : MvPowerSeries (Fin n) K →ₗ[K] K := MvPowerSeries.coeff (I + finsuppOfFun a0)
    have e := congrArg (fun P => C P) h0
    rw [map_sum C, C.map_zero] at e
    dsimp only [C] at e
    rw [Finset.sum_eq_single a0] at e
    · rw [coeff_mul, Finset.sum_eq_single (finsuppOfFun a0, I)] at e
      · rwa [coeff_finsuppOfFun_prodOneAddXPow, one_mul] at e
      · intro q hq hne
        by_contra hc
        exact hne (Prod.ext (key a0 ha0 q hq hc).1 (key a0 ha0 q hq hc).2.1)
      · intro h
        exfalso
        apply h
        rw [Finset.mem_antidiagonal]
        exact add_comm (finsuppOfFun a0) I
    · intro b hb hba
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      by_contra hc
      exact hba (key b hb q hq hc).2.2
    · intro h
      exact absurd ha0 h
  by_cases hab : a = a0
  · rw [hab]
    exact hF0
  · refine ih (E.erase a0) (Finset.erase_ssubset ha0) (fun b hb => hE b (Finset.mem_of_mem_erase hb))
      (fun b hb => hF b (Finset.mem_of_mem_erase hb)) ?_ a (Finset.mem_erase.mpr ⟨hab, ha⟩)
    rw [← Finset.add_sum_erase E _ ha0, hF0, mul_zero, zero_add] at h0
    exact h0

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OneAddXPowProduct
