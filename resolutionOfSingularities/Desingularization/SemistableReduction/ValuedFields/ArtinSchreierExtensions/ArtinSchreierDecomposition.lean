import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierReduction
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

theorem coeff_pow_one (S : C[X]) : (S ^ p).coeff 1 = 0 := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand hp.out.pos, if_neg hp.out.not_dvd_one, map_zero]

theorem coeff_pow_succ (S : C[X]) (j : ℕ) : (S ^ p).coeff (p ^ (j + 1)) = S.coeff (p ^ j) ^ p := by
  rw [← map_frobenius_expand p, coeff_map, pow_succ, coeff_expand_mul hp.out.pos, frobenius_def]

theorem lambda_frobenius (N : ℕ) (S : C[X]) (hS : S.coeff (p ^ N) = 0) : coefficient p N 1 (S ^ p) = coefficient p N 1 S := by
  unfold coefficient
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [one_mul, pow_zero, coeff_pow_one, root_zero, add_zero, hS, coeff_pow_succ, root_succ_pow]

theorem natDegree_le_of_mem {N : ℕ} (R : C[X]) (h : (R ^ p - R).natDegree ≤ N) : R.natDegree ≤ N := by
  by_cases h0 : R.natDegree = 0
  · omega
  · have hR : R ≠ 0 := by rintro rfl; simp at h0
    have hpow : (R ^ p).natDegree = p * R.natDegree :=
      natDegree_pow' (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hR))
    have hlt : R.natDegree < (R ^ p).natDegree := by
      rw [hpow]; have := hp.out.two_le; nlinarith [Nat.pos_of_ne_zero h0]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt] at h
    omega

theorem exists_decomposition (N : ℕ) (P : C[X]) (hP : P.natDegree ≤ N) (c : C) : ∃ R : C[X],
    P = (∑ i ∈ Finset.range (N + 1), Polynomial.C (generator p N i (taylor c P)) * (X - Polynomial.C c) ^ i)
      + R ^ p - R := by
  obtain ⟨R, hR⟩ := mem_iff.mp (exists_reduction (p := p) N (taylor c P) (by rwa [natDegree_taylor]))
  have hback : ∀ Q : C[X], (taylor c Q).comp (X - Polynomial.C c) = Q := by
    intro Q
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hQ : (toFun p N (taylor c P)).comp (X - Polynomial.C c) =
      ∑ i ∈ Finset.range (N + 1), Polynomial.C (generator p N i (taylor c P)) * (X - Polynomial.C c) ^ i := by
    simp only [toFun, sum_comp, mul_comp, C_comp, X_pow_comp]
  refine ⟨R.comp (X - Polynomial.C c), ?_⟩
  have h2 : taylor c P = toFun p N (taylor c P) + (R ^ p - R) := by rw [hR]; abel
  have h3 := congrArg (fun Q => Q.comp (X - Polynomial.C c)) h2
  simp only [hback, add_comp, sub_comp, pow_comp, hQ] at h3
  rw [add_sub_assoc]; exact h3

theorem natDegree_eq (N : ℕ) (b : ℕ → C) (c : C) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.C (b i) * (X - Polynomial.C c) ^ i).natDegree ≤ N := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition

namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition

theorem exists_unique_frobenius_decomposition (p : ℕ) [hp : Fact p.Prime] : ArtinSchreierExtension.{u} p := by
  intro C _ _ _ P
  classical
  set N := P.natDegree + 1 with hN
  have hPN : P.natDegree ≤ N := by omega
  refine ⟨N, N, fun i c => generator p N i (taylor c P),
    fun i => if p ∣ i ∨ N < i then 0 else
      ∑ j ∈ Finset.range (N + 1), (hasseDeriv (i * p ^ j) P) ^ (p ^ (N - j)), ?_, ?_, ?_, ?_⟩
  · intro i c
    simp only [generator]
    split_ifs with h
    · simp [hp.out.ne_zero]
    · unfold coefficient
      rw [sum_pow_char_pow, eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e := root_pow (p := p) j ((taylor c P).coeff (i * p ^ j))
      rw [eval_pow, ← taylor_coeff]
      conv_rhs => rw [← e]
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hjN]
  · intro i c h
    simp only [generator, if_pos h]
  · intro c
    exact exists_decomposition N P hPN c
  · intro c c'
    obtain ⟨R, hR⟩ := exists_decomposition (p := p) N P hPN c
    set Q := ∑ i ∈ Finset.range (N + 1), Polynomial.C (generator p N i (taylor c P)) * (X - Polynomial.C c) ^ i
      with hQ
    refine ⟨fun j => root p j ((taylor c' Q).coeff (p ^ j)), ?_, fun j => by rw [root_pow, taylor_coeff]⟩
    have hRdeg : R.natDegree ≤ N := by
      refine natDegree_le_of_mem R ?_
      have : R ^ p - R = P - Q := by rw [hR]; abel
      rw [this]
      exact (natDegree_sub_le _ _).trans (max_le hPN (natDegree_eq N _ c))
    have hcoeff : (taylor c' R).coeff (p ^ N) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [natDegree_taylor]
      exact lt_of_le_of_lt hRdeg (Nat.lt_pow_self hp.out.one_lt)
    have htay : taylor c' P = taylor c' Q + (taylor c' R) ^ p - taylor c' R := by
      conv_lhs => rw [hR]
      rw [map_sub, map_add, taylor_pow]
    have hb : generator p N 1 (taylor c' P) = coefficient p N 1 (taylor c' P) := by
      simp only [generator]; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hp.out.not_dvd_one, by omega⟩)]
    show generator p N 1 (taylor c' P) = _
    rw [hb, htay, coefficient_sub, lambda_add, lambda_frobenius N _ hcoeff, add_sub_cancel_right]
    simp only [coefficient, one_mul]

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions
