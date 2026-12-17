import Mathlib

noncomputable section
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem monomial_coeff_mem_of_comp_C_mul_X_mem {k K : Type u} [Field k] (vk : Valuation k NNReal) [Field K] [Algebra k K] (N : Set (Polynomial K))
    (h0 : (0 : Polynomial K) ∈ N) (hadd : ∀ p ∈ N, ∀ q ∈ N, p + q ∈ N)
    (hC : ∀ c : k, vk c ≤ 1 → ∀ p ∈ N, C (algebraMap k K c) * p ∈ N)
    (hσ : ∀ l : k, vk l = 1 → ∀ p ∈ N, p.comp (C (algebraMap k K l) * X) ∈ N)
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1) :
    ∀ p ∈ N, ∀ d : ℕ, monomial d (p.coeff d) ∈ N := by
  intro p hp d
  classical
  set n := p.natDegree + 1 with hn
  by_cases hd : d < n
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
  obtain ⟨l, hl1, hl2⟩ := hΛ n
  let v : Fin n → vk.integer := fun i => ⟨l i, (Valuation.mem_integer_iff _ _).2 (hl1 i).le⟩
  have hdet : IsUnit (Matrix.vandermonde v).det := by
    apply (Valuation.integer.integers vk).isUnit_of_one'
    rw [Matrix.det_vandermonde]
    show vk ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) : vk.integer) : k) = 1
    push_cast
    rw [map_prod]; refine Finset.prod_eq_one fun i _ => ?_
    rw [map_prod]; refine Finset.prod_eq_one fun j hj => ?_
    exact hl2 j i (ne_of_gt (Finset.mem_Ioi.1 hj))
  have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde v) hdet
  set c : Fin n → k := fun i => (((Matrix.vandermonde v)⁻¹ ⟨d, hd⟩ i : vk.integer) : k) with hc
  have hc1 : ∀ i, vk (c i) ≤ 1 := fun i => ((Matrix.vandermonde v)⁻¹ ⟨d, hd⟩ i).2
  have hmem : (∑ i, C (algebraMap k K (c i)) * p.comp (C (algebraMap k K (l i)) * X)) ∈ N :=
    Finset.sum_induction _ (· ∈ N) (fun a b ha hb => hadd a ha b hb) h0
      fun i _ => hC _ (hc1 i) _ (hσ _ (hl1 i) p hp)
  convert hmem using 1
  ext e
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, comp_C_mul_X_coeff, coeff_monomial]
  have hsum : ∑ i, algebraMap k K (c i) * (p.coeff e * algebraMap k K (l i) ^ e) =
      algebraMap k K (∑ i, c i * l i ^ e) * p.coeff e := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]; ring
  rw [hsum]
  by_cases he : e < n
  · have key := congrFun (congrFun hinv ⟨d, hd⟩) ⟨e, he⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at key
    have key' : ∑ i, c i * l i ^ e = if d = e then 1 else 0 := by
      have := congrArg (fun x : vk.integer => (x : k)) key
      simp only [Matrix.vandermonde_apply] at this
      push_cast at this
      rw [this]
      by_cases hde : d = e
      · subst hde; simp
      · have : (⟨d, hd⟩ : Fin n) ≠ ⟨e, he⟩ := fun h => hde (congrArg Fin.val h)
        simp [hde, this]
    rw [key']
    by_cases hde : d = e
    · subst hde; simp
    · simp [hde]
  · have hpe : p.coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hde : d ≠ e := by omega
    simp [hpe, hde]

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
