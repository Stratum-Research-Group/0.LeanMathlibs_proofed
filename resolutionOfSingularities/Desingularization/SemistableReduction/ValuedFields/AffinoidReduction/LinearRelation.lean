import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RecursiveLift
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift

section
variable {K P Q : Type u} [Field K] [Field P] [Field Q]

theorem exists_linear_relation (η : K → P) (i : P →+* Q) (ψ : K → Q) (K' B : Set P)
    (hrel : ∀ (r' : ℕ) (g : Fin r' → K) (c : Fin r' → P), (∀ s, c s ∈ K') → ∑ s, c s * η (g s) = 0 →
      ∃ (e : ℕ) (a : Fin e → P) (d : Fin e → Fin r' → P), (∀ l, a l ∈ K') ∧
        (∀ l s, d l s ∈ B) ∧ (∀ l, ∑ s, d l s * η (g s) = 0) ∧ ∀ s, c s = ∑ l, a l * d l s)
    (hB : ∀ (r' : ℕ) (g : Fin r' → K) (d : Fin r' → P), (∀ s, d s ∈ B) → ∑ s, d s * η (g s) = 0 →
      ∑ s, i (d s) * ψ (g s) = 0)
    (r' : ℕ) (g : Fin r' → K) (c : Fin r' → P) (hc : ∀ s, c s ∈ K') (h : ∑ s, c s * η (g s) = 0) :
    ∑ s, i (c s) * ψ (g s) = 0 := by
  obtain ⟨e, a, d, -, hd, hdr, hcs⟩ := hrel r' g c hc h
  simp_rw [hcs, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hB r' g (d l) (hd l) (hdr l), mul_zero]

lemma sum_support {r : ℕ} {M : Type*} [AddCommMonoid M] (G : MvPolynomial (Fin r) P)
    (F : (Fin r →₀ ℕ) → M) : ∑ d ∈ G.support, F d = ∑ k : Fin G.support.card, F (G.support.equivFin.symm k) := by
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv G.support.equivFin _ _ (fun x => by simp)

theorem exists_polynomial_relation (η : K →+* P) (i : P →+* Q) (ψ : K →+* Q) (K' : Set P)
    (hlin : ∀ (r' : ℕ) (g : Fin r' → K) (c : Fin r' → P), (∀ s, c s ∈ K') → ∑ s, c s * η (g s) = 0 →
      ∑ s, i (c s) * ψ (g s) = 0)
    (r : ℕ) (g : Fin r → K) (G : MvPolynomial (Fin r) P) (hG : ∀ I, G.coeff I ∈ K')
    (h : MvPolynomial.eval (fun l => η (g l)) G = 0) :
    MvPolynomial.eval₂ i (fun l => ψ (g l)) G = 0 := by
  rw [MvPolynomial.eval_eq, sum_support] at h
  rw [MvPolynomial.eval₂_eq, sum_support]
  have := hlin _ (fun k => ∏ l, g l ^ (G.support.equivFin.symm k : Fin r →₀ ℕ) l)
    (fun k => G.coeff (G.support.equivFin.symm k)) (fun k => hG _) (by
      rw [← h]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_prod]; simp_rw [map_pow]
      congr 1
      refine (Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      rw [Finsupp.mem_support_iff, not_not] at hx; rw [hx, pow_zero])
  rw [← this]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_prod (ψ : K →+* Q)]; simp_rw [map_pow]
  congr 1
  refine Finset.prod_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [Finsupp.mem_support_iff, not_not] at hx; rw [hx, pow_zero]
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem isUnit_det {F : Type u} [Field F] {M : ℕ} (A : Matrix (Fin M) (Fin M) F)
    (htri : ∀ a l, a < l → A a l = 0) (hd : ∀ a, A a a ≠ 0) : IsUnit A.det := by
  rw [Matrix.det_of_isLowerTriangular A (fun a l h => htri a l h), isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  exact fun a _ => hd a

theorem closedBall_le {M : ℕ} (M1 M2 : Matrix (Fin M) (Fin M) Q) (hW : ∀ a l, ‖(M1 * M2⁻¹) a l‖ ≤ 1)
    (hdet : IsUnit M2.det) (y : Fin M → Q) (hy : ∀ a, ‖∑ l, M2 a l * y l‖ ≤ 1) (a : Fin M) :
    ‖∑ l, M1 a l * y l‖ ≤ 1 := by
  have e : (fun a => ∑ l, M1 a l * y l) = (M1 * M2⁻¹).mulVec (M2.mulVec y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    rfl
  have e2 : ∑ l, M1 a l * y l = ((M1 * M2⁻¹).mulVec (M2.mulVec y)) a := congrFun e a
  rw [e2]
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hW a l) (norm_nonneg _) (hy l)
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialRelationLift
