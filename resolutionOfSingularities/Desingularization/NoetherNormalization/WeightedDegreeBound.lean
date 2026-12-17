import Mathlib

open MvPolynomial Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ σ : Type*} [Field κ]

def IsWeightedDegreeBounded (N : ℕ) (Q : (MvPolynomial σ κ)[X]) : Prop :=
  ∀ i ≤ Q.natDegree, (Q.coeff i).totalDegree + i * N ≤ Q.natDegree * N

lemma exists_max_totalDegree_add_mul (N : ℕ) (Q : (MvPolynomial σ κ)[X]) (hQ : Q ≠ 0) :
    ∃ i0 ∈ Q.support, (∀ i ∈ Q.support, (Q.coeff i).totalDegree + i * N ≤
        (Q.coeff i0).totalDegree + i0 * N) ∧
      ∀ i ∈ Q.support, i0 < i → (Q.coeff i).totalDegree + i * N <
        (Q.coeff i0).totalDegree + i0 * N := by
  classical
  have hne : Q.support.Nonempty := Polynomial.support_nonempty.2 hQ
  obtain ⟨a, ha, hE⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (Q.coeff i).totalDegree + i * N)
  set E := Q.support.sup (fun i => (Q.coeff i).totalDegree + i * N)
  have hS : (Q.support.filter (fun i => (Q.coeff i).totalDegree + i * N = E)).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨ha, hE.symm⟩⟩
  set i0 := (Q.support.filter (fun i => (Q.coeff i).totalDegree + i * N = E)).max' hS
  have hi0 := Finset.max'_mem _ hS
  rw [Finset.mem_filter] at hi0
  refine ⟨i0, hi0.1, fun i hi => ?_, fun i hi hlt => ?_⟩
  · rw [hi0.2]; exact Finset.le_sup (f := fun i => (Q.coeff i).totalDegree + i * N) hi
  · rw [hi0.2]
    have hle : (Q.coeff i).totalDegree + i * N ≤ E :=
      Finset.le_sup (f := fun i => (Q.coeff i).totalDegree + i * N) hi
    refine lt_of_le_of_ne hle fun heq => ?_
    have : i ≤ i0 := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hi, heq⟩)
    omega

theorem isWeightedDegreeBounded_of_mul {N : ℕ} {Q Q' : (MvPolynomial σ κ)[X]} (hQ : Q.Monic) (hQ' : Q'.Monic)
    (h : IsWeightedDegreeBounded N (Q * Q')) : IsWeightedDegreeBounded N Q := by
  classical
  by_contra hcon
  simp only [IsWeightedDegreeBounded, not_forall, not_le] at hcon
  obtain ⟨i1, hi1, hv⟩ := hcon
  obtain ⟨i0, hi0, hmax, hlt⟩ := exists_max_totalDegree_add_mul N Q hQ.ne_zero
  obtain ⟨j0, hj0, hmax', hlt'⟩ := exists_max_totalDegree_add_mul N Q' hQ'.ne_zero
  set r := Q.natDegree
  set r' := Q'.natDegree
  have hQi1 : Q.coeff i1 ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hv
    have := Nat.mul_le_mul_right N hi1; omega
  have hE : r * N < (Q.coeff i0).totalDegree + i0 * N :=
    lt_of_lt_of_le hv (hmax i1 (Polynomial.mem_support_iff.2 hQi1))
  have hE' : r' * N ≤ (Q'.coeff j0).totalDegree + j0 * N := by
    have := hmax' r' (Polynomial.mem_support_iff.2 (by rw [hQ'.coeff_natDegree]; exact one_ne_zero))
    rwa [hQ'.coeff_natDegree, totalDegree_one, zero_add] at this
  have hi0r : i0 ≤ r := Polynomial.le_natDegree_of_mem_supp _ hi0
  have hj0r : j0 ≤ r' := Polynomial.le_natDegree_of_mem_supp _ hj0
  have hdeg : (Q * Q').natDegree = r + r' := hQ.natDegree_mul hQ'
  set n := i0 + j0
  set T := (Q.coeff i0).totalDegree + (Q'.coeff j0).totalDegree
  have hnN : n * N = i0 * N + j0 * N := by rw [add_mul]
  have hTpos : 0 < T + n * N - (r + r') * N := by
    have : (r + r') * N = r * N + r' * N := by rw [add_mul]
    omega
  have hc := Polynomial.coeff_mul Q Q' n
  have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  rw [← Finset.add_sum_erase _ _ hmem] at hc
  set rest := ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (i0, j0),
    Q.coeff x.1 * Q'.coeff x.2
  have ht0 : (Q.coeff i0 * Q'.coeff j0).totalDegree = T :=
    totalDegree_mul_of_isDomain (Polynomial.mem_support_iff.1 hi0)
      (Polynomial.mem_support_iff.1 hj0)
  have hrest : rest.totalDegree < T := by
    refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    have hT : 0 < T := by
      have := Nat.mul_le_mul_right N hi0r
      have := Nat.mul_le_mul_right N hj0r
      omega
    refine (Finset.sup_lt_iff hT).2 fun x hx => ?_
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hq : Q.coeff x.1 = 0
    · rw [hq, zero_mul, totalDegree_zero]; exact hT
    by_cases hq' : Q'.coeff x.2 = 0
    · rw [hq', mul_zero, totalDegree_zero]; exact hT
    refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    have hxN : (x.1 + x.2) * N = x.1 * N + x.2 * N := by rw [add_mul]
    rw [hx] at hxN
    have hs1 := Polynomial.mem_support_iff.2 hq
    have hs2 := Polynomial.mem_support_iff.2 hq'
    rcases lt_trichotomy x.1 i0 with h1 | h1 | h1
    · have h2 : j0 < x.2 := by omega
      have a1 := hmax x.1 hs1
      have a2 := hlt' x.2 hs2 h2
      omega
    · exfalso; apply hne; ext
      · exact h1
      · simp only; omega
    · have a1 := hlt x.1 hs1 h1
      have a2 := hmax' x.2 hs2
      omega
  have hcdeg : ((Q * Q').coeff n).totalDegree = T := by
    rw [hc, totalDegree_add_eq_left_of_totalDegree_lt (by rw [ht0]; exact hrest), ht0]
  have hb := h n (by rw [hdeg]; omega)
  rw [hcdeg, hdeg] at hb
  omega

end Desingularization.FiniteGeneration.WeightedIntegrality
