import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ValuationMatching

open scoped NNReal
open Polynomial

namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries
namespace MatchedPairs

variable {F N : Type*} [Field F] [NormedField N] [IsUltrametricDist N]

theorem nnnorm_add_le_max (a b : N) : ‖a + b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := by
  have := IsUltrametricDist.norm_add_le_max a b
  exact_mod_cast this

theorem nnnorm_sub_le_max (a b : N) : ‖a - b‖₊ ≤ max ‖a‖₊ ‖b‖₊ := by
  have := nnnorm_add_le_max a (-b)
  rwa [nnnorm_neg, ← sub_eq_add_neg] at this

theorem nnnorm_coeff_prod_X_sub_C_mul_pow_le (r : ℝ≥0) (s : Multiset N) (i : ℕ) :
    ‖((s.map fun y => (X - Polynomial.C y : N[X])).prod).coeff i‖₊ * r ^ i ≤ (s.map fun y => max r ‖y‖₊).prod := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    set P := (s.map fun y => (X - Polynomial.C y : N[X])).prod with hP
    set B := (s.map fun y => max r ‖y‖₊).prod with hB
    cases i with
    | zero =>
      rw [mul_coeff_zero, pow_zero, mul_one, nnnorm_mul]
      have h0 := ih 0
      rw [pow_zero, mul_one] at h0
      have h1 : ‖(X - Polynomial.C y : N[X]).coeff 0‖₊ ≤ max r ‖y‖₊ := by simp
      exact mul_le_mul' h1 h0
    | succ i =>
      rw [coeff_X_sub_C_mul, mul_comm y]
      have h0 := ih i
      have h1 := ih (i + 1)
      have h2 : ‖P.coeff i‖₊ * r ^ (i + 1) ≤ max r ‖y‖₊ * B := by
        calc ‖P.coeff i‖₊ * r ^ (i + 1) = r * (‖P.coeff i‖₊ * r ^ i) := by ring
          _ ≤ max r ‖y‖₊ * B := mul_le_mul' (le_max_left _ _) h0
      have h3 : ‖P.coeff (i + 1) * y‖₊ * r ^ (i + 1) ≤ max r ‖y‖₊ * B := by
        rw [nnnorm_mul]
        calc ‖P.coeff (i + 1)‖₊ * ‖y‖₊ * r ^ (i + 1) = ‖y‖₊ * (‖P.coeff (i + 1)‖₊ * r ^ (i + 1)) := by ring
          _ ≤ max r ‖y‖₊ * B := mul_le_mul' (le_max_right _ _) h1
      rcases le_total ‖P.coeff i‖₊ ‖P.coeff (i + 1) * y‖₊ with h4 | h4
      · exact le_trans (mul_le_mul_left (le_trans (nnnorm_sub_le_max _ _) (by rw [max_eq_right h4])) _) h3
      · exact le_trans (mul_le_mul_left (le_trans (nnnorm_sub_le_max _ _) (by rw [max_eq_left h4])) _) h2

theorem max_nnnorm_le_nnnorm_sub (z y : N) (h : ‖z‖₊ ≤ ‖z - y‖₊) : max ‖z‖₊ ‖y‖₊ ≤ ‖z - y‖₊ := by
  refine max_le h ?_
  have h1 : y = z - (z - y) := by ring
  calc ‖y‖₊ = ‖z - (z - y)‖₊ := by rw [← h1]
    _ ≤ max ‖z‖₊ ‖z - y‖₊ := nnnorm_sub_le_max _ _
    _ = ‖z - y‖₊ := max_eq_right h

theorem prod_max_nnnorm_le_nnnorm_eval_prod (z : N) (s : Multiset N) (h : ∀ y ∈ s, ‖z‖₊ ≤ ‖z - y‖₊) :
    (s.map fun y => max ‖z‖₊ ‖y‖₊).prod ≤ ‖((s.map fun y => (X - Polynomial.C y : N[X])).prod).eval z‖₊ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, eval_mul, nnnorm_mul]
    refine mul_le_mul' ?_ (ih fun y' hy' => h y' (Multiset.mem_cons_of_mem hy'))
    simpa using max_nnnorm_le_nnnorm_sub z y (h y (Multiset.mem_cons_self _ _))

variable {v : Valuation F ℝ≥0} {M : F → N → Prop}

theorem exists_root_matched_of_eval₂_eq_zero [IsAlgClosed N] (h : IsValuationMatching v M) {K : Type*} [CommRing K] (φ : K →+* F) (ψ : K →+* N) (hK : ∀ c, M (φ c) (ψ c))
    (hφ : Function.Injective φ)     (f : K[X]) (hf : f.Monic) (β : F) (hβ : β ≠ 0) (h0 : f.eval₂ φ β = 0) : ∃ y : N, f.eval₂ ψ y = 0 ∧ M β y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := h.ex β
  have hzβ : ‖z‖₊ = v β := h.norm _ _ hz
  have : Nontrivial K := φ.domain_nontrivial
  have hf0 : f ≠ 0 := hf.ne_zero
  have hmon : (f.map ψ).Monic := hf.map ψ
  have hfac : f.map ψ = ((f.map ψ).roots.map fun y => (X - Polynomial.C y : N[X])).prod :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hmon
  have hfar : ∀ y ∈ (f.map ψ).roots, ‖z‖₊ ≤ ‖z - y‖₊ := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hy0 : f.eval₂ ψ y = 0 := by
      rw [← eval_map]; exact (mem_roots hmon.ne_zero).1 hy
    refine hcon y hy0 (h.of_nnnorm_sub_lt hz ?_)
    rwa [← nnnorm_neg, neg_sub]
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image f.support (fun i => v (φ (f.coeff i) * β ^ i)) (by simpa using hf0)
  set m := v (φ (f.coeff i0) * β ^ i0) with hm
  have hinj : ∀ c : K, c ≠ 0 → φ c ≠ 0 := fun c hc => (map_ne_zero_iff φ hφ).2 hc
  have hmpos : 0 < m := by
    rw [pos_iff_ne_zero, hm, Valuation.ne_zero_iff]
    exact mul_ne_zero (hinj _ (mem_support_iff.1 hi0)) (pow_ne_zero _ hβ)
  have hsum := h.agreeAtLevel_sum f.support (fun i => φ (f.coeff i) * β ^ i) (fun i => ψ (f.coeff i) * z ^ i) hmpos
    (fun i hi => h.agreeAtLevel_of_le (h.mul _ _ _ _ (hK _) (h.pow hz i)) (hmax i hi))
  have e1 : ∑ i ∈ f.support, φ (f.coeff i) * β ^ i = 0 := by rw [← h0, eval₂_eq_sum, Polynomial.sum_def]
  have e2 : ∑ i ∈ f.support, ψ (f.coeff i) * z ^ i = (f.map ψ).eval z := by rw [eval_map, eval₂_eq_sum, Polynomial.sum_def]
  rw [e1, e2] at hsum
  have hlt := hsum.nnnorm_lt_of_fst_eq_zero hmpos
  have hge : m ≤ ‖(f.map ψ).eval z‖₊ := by
    have c1 := nnnorm_coeff_prod_X_sub_C_mul_pow_le ‖z‖₊ (f.map ψ).roots i0
    have c2 := prod_max_nnnorm_le_nnnorm_eval_prod z (f.map ψ).roots hfar
    rw [← hfac] at c1 c2
    refine le_trans ?_ (le_trans c1 c2)
    rw [hm, map_mul, map_pow, Polynomial.coeff_map, h.norm _ _ (hK _), hzβ]
  exact absurd hlt (not_lt.2 hge)

end MatchedPairs
end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
