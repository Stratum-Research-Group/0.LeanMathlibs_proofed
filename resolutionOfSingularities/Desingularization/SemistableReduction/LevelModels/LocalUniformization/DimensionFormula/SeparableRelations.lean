import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
open MvPolynomial

theorem exists_common_denominator_adjoin {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Set L)
    (t : Finset (IntermediateField.adjoin k S)) :
    ∃ D ∈ Algebra.adjoin k S, D ≠ 0 ∧ ∀ c ∈ t, D * (c : L) ∈ Algebra.adjoin k S := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp⟩
  | insert c t hc ih =>
    obtain ⟨D, hD, hD0, hDt⟩ := ih
    obtain ⟨r, hr, s, hs, hcs⟩ := (IntermediateField.mem_adjoin_iff_div).1 c.2
    by_cases s0 : s = 0
    · refine ⟨D, hD, hD0, ?_⟩
      intro c' hc'
      rcases Finset.mem_insert.1 hc' with rfl | h
      · rw [hcs, s0, div_zero, mul_zero]; exact zero_mem _
      · exact hDt _ h
    refine ⟨D * s, mul_mem hD hs, mul_ne_zero hD0 s0, ?_⟩
    intro c' hc'
    rcases Finset.mem_insert.1 hc' with rfl | h
    · rw [hcs, mul_assoc, mul_div_cancel₀ _ s0]; exact mul_mem hD hr
    · rw [mul_comm D s, mul_assoc]; exact mul_mem hs (hDt _ h)

theorem pderiv_none_rename_some {k : Type*} [CommRing k] {d : ℕ} (Q : MvPolynomial (Fin d) k) :
    pderiv none (rename some Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename some Q h
  simp at this

theorem exists_mvPolynomial_pderiv_ne_zero_of_isSeparable {k L : Type*} [Field k] [Field L] [Algebra k L] {d : ℕ} (b : Fin d → L) (x : L)
    (hx : IsSeparable (IntermediateField.adjoin k (Set.range b)) x) :
    ∃ P : MvPolynomial (Option (Fin d)) k, aeval (fun o => Option.elim o x b) P = 0 ∧
      aeval (fun o => Option.elim o x b) (pderiv none P) ≠ 0 := by
  classical
  set F := IntermediateField.adjoin k (Set.range b)
  set μ := minpoly F x
  have h0 : Polynomial.aeval x μ = 0 := minpoly.aeval F x
  have h1 : Polynomial.aeval x (Polynomial.derivative μ) ≠ 0 := hx.aeval_derivative_ne_zero h0
  set N := μ.natDegree
  obtain ⟨D, hD, hD0, hDc⟩ := exists_common_denominator_adjoin (k := k) (Set.range b) ((Finset.range (N + 1)).image μ.coeff)
  have hQ : ∀ n, ∃ Q : MvPolynomial (Fin d) k, aeval b Q = D * (μ.coeff n : L) := by
    intro n
    by_cases hn : n < N + 1
    · have := hDc _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, rfl⟩)
      rw [Algebra.adjoin_range_eq_range_aeval] at this
      obtain ⟨Q, hQ⟩ := this
      exact ⟨Q, hQ⟩
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  choose Q hQ using hQ
  let g : Option (Fin d) → L := fun o => Option.elim o x b
  have hg : g ∘ some = b := rfl
  refine ⟨∑ n ∈ Finset.range (N + 1), rename some (Q n) * X none ^ n, ?_, ?_⟩
  · have e := Polynomial.aeval_eq_sum_range (p := μ) x
    rw [h0] at e
    simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
    change ∑ n ∈ Finset.range (N + 1), aeval (g ∘ some) (Q n) * g none ^ n = 0
    rw [hg]
    simp only [hQ, g, Option.elim]
    rw [show (0 : L) = D * 0 by ring, e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  · have hμ := Polynomial.as_sum_range_C_mul_X_pow μ
    have e1 : Polynomial.aeval x (Polynomial.derivative μ) =
        ∑ n ∈ Finset.range (N + 1), (μ.coeff n : L) * n * x ^ (n - 1) := by
      conv_lhs => rw [hμ]
      simp [Polynomial.derivative_X_pow, IntermediateField.algebraMap_apply]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1] at h1
    simp only [map_sum, pderiv_mul, pderiv_none_rename_some, pderiv_pow, pderiv_X_self, zero_mul, zero_add,
      mul_one]
    simp only [map_mul, map_pow, map_natCast, aeval_rename, aeval_X]
    change ∑ n ∈ Finset.range (N + 1), aeval (g ∘ some) (Q n) * (n * g none ^ (n - 1)) ≠ 0
    rw [hg]
    simp only [hQ, g, Option.elim]
    have : ∑ n ∈ Finset.range (N + 1), D * (μ.coeff n : L) * (n * x ^ (n - 1)) =
        D * ∑ n ∈ Finset.range (N + 1), (μ.coeff n : L) * n * x ^ (n - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [this]; exact mul_ne_zero hD0 h1
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
