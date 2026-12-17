import Foliation.AllRanks.Local.Splitting.ResidueFactorisation

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Matrix Polynomial

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

section Eig
variable {d : ℕ}

theorem exists_integral_left_eigenvector (A : Matrix (Fin d) (Fin d) Ω) {θ : Ω} (hθ : A.charpoly.IsRoot θ) :
    ∃ v : Fin d → Ω, IsIntegralVector v ∧ (∃ i, ‖v i‖ = 1) ∧ v ᵥ* A = θ • v := by
  classical
  have hdet : (Matrix.scalar (Fin d) θ - A).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hθ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hne : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv0 (_root_.funext h)
  obtain ⟨i₁, hi₁⟩ := hne
  have : Nonempty (Fin d) := ⟨i₁⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖v i‖)
  have hv0' : v i₀ ≠ 0 := fun h => hi₁ (norm_eq_zero.1 (le_antisymm (by simpa [h] using hi₀ i₁) (norm_nonneg _)))
  have hpos : 0 < ‖v i₀‖ := norm_pos_iff.2 hv0'
  refine ⟨(v i₀)⁻¹ • v, fun i => ?_, ⟨i₀, ?_⟩, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, _root_.mul_one]; exact hi₀ i
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv0', norm_one]
  · have e : v ᵥ* A = θ • v := by
      rw [Matrix.vecMul_sub] at hv
      have h2 : v ᵥ* Matrix.scalar (Fin d) θ = θ • v := by
        ext j; simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
      rw [h2, sub_eq_zero] at hv; exact hv.symm
    rw [Matrix.smul_vecMul, e, smul_comm]

theorem vecMul_aeval_of_left_eigenvector (A : Matrix (Fin d) (Fin d) Ω) {θ : Ω} {v : Fin d → Ω} (h : v ᵥ* A = θ • v)
    (p : Polynomial Ω) : v ᵥ* aeval A p = p.eval θ • v := by
  have hpow : ∀ k : ℕ, v ᵥ* A ^ k = θ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, h, smul_smul, pow_succ]
  rw [aeval_eq_sum_range, eval_eq_sum_range, Matrix.vecMul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.vecMul_smul, hpow, smul_smul]

theorem norm_eval_eigenvalue_lt_one {A : Matrix (Fin d) (Fin d) Ω} {p : Polynomial Ω} (hp : Statement.IsSmallMatrix (aeval A p)) {θ : Ω}
    (hθ : A.charpoly.IsRoot θ) : ‖p.eval θ‖ < 1 := by
  obtain ⟨v, hvi, ⟨i, hi⟩, hv⟩ := exists_integral_left_eigenvector A hθ
  have := isInMaximalIdealVector_vecMul_isSmallMatrix hvi hp i
  rw [vecMul_aeval_of_left_eigenvector A hv p, Pi.smul_apply, smul_eq_mul, norm_mul, hi, _root_.mul_one] at this
  exact this

theorem multiset_sum_eq_sum_sub_add (t : Multiset Ω) (lam : Ω) :
    t.sum = (t.map fun θ => θ - lam).sum + (Multiset.card t : Ω) * lam := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; push_cast; ring

theorem norm_multiset_sum_lt_one (t : Multiset Ω) (h : ∀ x ∈ t, ‖x‖ < 1) : ‖t.sum‖ < 1 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Multiset.mem_cons_self a t)) (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)))

theorem norm_trace_eq_one_of_eigenvalues_congr [IsAlgClosed Ω] (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) (A : Matrix (Fin d) (Fin d) Ω)
    (hd : 0 < d) (lam : Ω) (hlam : ‖lam‖ = 1) (h : ∀ θ, A.charpoly.IsRoot θ → ‖θ - lam‖ < 1) : ‖A.trace‖ = 1 := by
  classical
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), multiset_sum_eq_sum_sub_add _ lam]
  have hcard : Multiset.card A.charpoly.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hsmall : ‖(A.charpoly.roots.map fun θ => θ - lam).sum‖ < 1 := by
    apply norm_multiset_sum_lt_one
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hx
    exact h θ ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).1 hθ)
  have hone : ‖(Multiset.card A.charpoly.roots : Ω) * lam‖ = 1 := by
    rw [hcard, norm_mul, hres d hd.ne', hlam, _root_.one_mul]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hone]; exact hsmall.ne), hone,
    max_eq_right hsmall.le]

theorem norm_coeff_prod_X_sub_C_lt_one (t : Multiset Ω) (ht : ∀ θ ∈ t, ‖θ‖ < 1) :
    ∀ k < Multiset.card t, ‖((t.map fun θ => X - C θ).prod).coeff k‖ < 1 := by
  induction t using Multiset.induction_on with
  | empty => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk
    have ha := ht a (Multiset.mem_cons_self a t)
    have ht' : ∀ θ ∈ t, ‖θ‖ < 1 := fun θ hθ => ht θ (Multiset.mem_cons_of_mem hθ)
    have hQ : IsIntegralPoly ((t.map fun θ => X - C θ).prod) := isIntegralPoly_prod_X_sub_C t fun θ hθ => (ht' θ hθ).le
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    rcases k with _ | j
    · rw [Polynomial.mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, _root_.mul_neg, norm_neg, norm_mul]
      calc ‖((t.map fun θ => X - C θ).prod).coeff 0‖ * ‖a‖ ≤ 1 * ‖a‖ :=
            mul_le_mul_of_nonneg_right (hQ 0) (norm_nonneg _)
        _ < 1 := by rw [_root_.one_mul]; exact ha
    · rw [coeff_mul_X_sub_C]
      rw [Multiset.card_cons] at hk
      refine lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt (ih ht' j (by omega)) ?_)
      rw [norm_mul]
      calc ‖((t.map fun θ => X - C θ).prod).coeff (j + 1)‖ * ‖a‖ ≤ 1 * ‖a‖ :=
            mul_le_mul_of_nonneg_right (hQ _) (norm_nonneg _)
        _ < 1 := by rw [_root_.one_mul]; exact ha

theorem exists_eigenvalue_norm_eq_one [IsAlgClosed Ω] (A : Matrix (Fin d) (Fin d) Ω) (hA : Statement.IsIntegralMatrix A) (hN : ¬ Statement.IsSmallMatrix (A ^ d)) :
    ∃ lam : Ω, A.charpoly.IsRoot lam ∧ ‖lam‖ = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hmon := Matrix.charpoly_monic A
  have hint : IsIntegralPoly A.charpoly := fun n => Foliation.AllRanks.Local.SplittingOperator.charpoly_coeff_norm_le_one_of_isIntegralMatrix hA n
  have hroots : ∀ θ ∈ A.charpoly.roots, ‖θ‖ < 1 := fun θ hθ => by
    have hr := (Polynomial.mem_roots hmon.ne_zero).1 hθ
    exact lt_of_le_of_ne (norm_le_one_of_isRoot_monic_integral hmon hint hr) (hcon θ hr)
  have hcard := IsAlgClosed.card_roots_eq_natDegree (p := A.charpoly)
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  have hdeg : A.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply hN
  have e : A ^ d = aeval A (X ^ d - A.charpoly) := by
    rw [_root_.map_sub, Matrix.aeval_self_charpoly, sub_zero, _root_.map_pow, aeval_X]
  rw [e]
  refine isSmallMatrix_aeval_of_coeff_small hA _ fun k => ?_
  rw [coeff_sub, coeff_X_pow]
  rcases lt_trichotomy k d with hk | hk | hk
  · rw [if_neg hk.ne, zero_sub, norm_neg, ← hprod]
    exact norm_coeff_prod_X_sub_C_lt_one _ hroots k (by rw [hcard, hdeg]; exact hk)
  · rw [if_pos hk]
    have h2 : k = A.charpoly.natDegree := by rw [hdeg]; exact hk
    have : A.charpoly.coeff k = 1 := by rw [h2]; exact hmon.coeff_natDegree
    rw [this, sub_self, norm_zero]; exact one_pos
  · rw [if_neg hk.ne', zero_sub, norm_neg, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hk), norm_zero]
    exact one_pos

end Eig

end Foliation.AllRanks.Local.Splitting
