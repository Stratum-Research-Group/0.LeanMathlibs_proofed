import Desingularization.SemistableReduction.ImmediateRadicialExtensions.NormOfProductOfLinearFactors
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

section
variable {C M S : Type u} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedField M] [IsUltrametricDist M] [NormedAlgebra C M] [NormedField S] [IsUltrametricDist S]

theorem exists_norm_sub_lt_one_of_eval₂_eq_zero (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖)
    (f : M →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) {u : S} (hu : ‖u‖ ≤ 1) (P : M[X]) (hP : P ≠ 0)
    (h0 : P.eval₂ f u = 0) : ∃ r : C, ‖u - f (algebraMap C M r)‖ < 1 := by
  classical
  let c : ℕ → C := fun k => if h : P.coeff k = 0 then 0 else Classical.choose (himm _ h)
  have hc0 : ∀ k, P.coeff k = 0 → c k = 0 := fun k h => by simp [c, h]
  have hc1 : ∀ k, P.coeff k ≠ 0 → ‖P.coeff k - algebraMap C M (c k)‖ < ‖P.coeff k‖ := by
    intro k h; simp only [c, dif_neg h]; exact Classical.choose_spec (himm _ h)
  have hcn : ∀ k, ‖c k‖ = ‖P.coeff k‖ := by
    intro k
    by_cases h : P.coeff k = 0
    · rw [hc0 k h, h, norm_zero, norm_zero]
    · rw [← norm_eq_of_norm_sub_lt (hc1 k h), norm_algebraMap']
  set n := P.natDegree + 1
  let q : C[X] := ∑ k ∈ Finset.range n, monomial k (c k)
  have hq : ∀ k, q.coeff k = c k := by
    intro k
    simp only [q, finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [hc0 k (coeff_eq_zero_of_natDegree_lt (by omega))]
  have hqdeg : q.natDegree < n := by
    have : q.natDegree ≤ P.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hq, hc0 N (coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN))]
    omega
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => ‖P.coeff k‖)
    ⟨0, by simp [n]⟩
  have hBpos : 0 < ‖P.coeff k₀‖ := by
    have := hmax P.natDegree (by simp [n])
    have h1 : 0 < ‖P.coeff P.natDegree‖ := norm_pos_iff.2 (by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP)
    linarith
  let g : C →+* S := f.comp (algebraMap C M)
  have hsmall : ‖q.eval₂ g u‖ < ‖P.coeff k₀‖ := by
    have e1 := eval₂_eq_sum_range' f (p := P) (n := n) (by omega) u
    have e2 := eval₂_eq_sum_range' g (p := q) hqdeg u
    have e : q.eval₂ g u = -(∑ i ∈ Finset.range n, f (P.coeff i - algebraMap C M (c i)) * u ^ i) := by
      have : ∑ i ∈ Finset.range n, g (q.coeff i) * u ^ i = ∑ i ∈ Finset.range n, f (P.coeff i) * u ^ i -
          ∑ i ∈ Finset.range n, f (P.coeff i - algebraMap C M (c i)) * u ^ i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, sub_mul, hq, g, RingHom.comp_apply]
        ring
      rw [e2, this, ← e1, h0, zero_sub]
    rw [e, norm_neg]
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range n) ⟨0, by simp [n]⟩ fun i => f (P.coeff i - algebraMap C M (c i)) * u ^ i
    refine hle.trans_lt ?_
    rw [norm_mul, hf, norm_pow]
    have hu' : ‖u‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    by_cases hPi : P.coeff i = 0
    · rw [hPi, hc0 i hPi, map_zero, sub_zero, norm_zero, zero_mul]; exact hBpos
    · calc ‖P.coeff i - algebraMap C M (c i)‖ * ‖u‖ ^ i ≤ ‖P.coeff i - algebraMap C M (c i)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hu'
        _ < ‖P.coeff i‖ := hc1 i hPi
        _ ≤ ‖P.coeff k₀‖ := hmax i hi
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  have hcoeff : q.coeff k₀ = q.leadingCoeff * ((q.roots.map fun a => X - Polynomial.C a).prod).coeff k₀ := by
    conv_lhs => rw [hsplit]
    rw [coeff_C_mul]
  have hev : q.eval₂ g u = g q.leadingCoeff * (q.roots.map fun a => u - g a).prod := by
    conv_lhs => rw [hsplit]
    rw [eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  by_contra hno
  push Not at hno
  have hall : ∀ r ∈ q.roots, max 1 ‖r‖ ≤ ‖u - g r‖ := by
    intro r _
    rcases le_or_gt ‖r‖ 1 with h | h
    · rw [max_eq_left h]; exact hno r
    · have hg : ‖g r‖ = ‖r‖ := by simp [g, hf, norm_algebraMap']
      rw [max_eq_right h.le, norm_sub_rev, norm_sub_eq_of_norm_lt (by rw [hg]; linarith), hg]
  have hB : ‖P.coeff k₀‖ ≤ ‖q.leadingCoeff‖ * (q.roots.map fun r => max 1 ‖r‖).prod := by
    rw [← hcn, ← hq, hcoeff, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_prod_X_sub_C_le _ _) (norm_nonneg _)
  have hB2 : ‖q.leadingCoeff‖ * (q.roots.map fun r => max 1 ‖r‖).prod ≤ ‖q.eval₂ g u‖ := by
    rw [hev, norm_mul]
    have hg : ‖g q.leadingCoeff‖ = ‖q.leadingCoeff‖ := by simp [g, hf, norm_algebraMap']
    rw [hg]
    exact mul_le_mul_of_nonneg_left (prod_max_one_norm_le_norm_prod g u _ hall) (norm_nonneg _)
  linarith

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
