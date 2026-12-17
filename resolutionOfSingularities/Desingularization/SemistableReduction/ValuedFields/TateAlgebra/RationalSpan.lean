import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.MonomialBasis
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
open MvPolynomial

variable {E : Type*} [NormedField E] (K' : Subfield E) {m : ℕ} (w : Fin m → E)

def rationalSubgroup : Subfield E where
  carrier := {x | ∃ P Q : MvPolynomial (Fin m) K', aeval w Q ≠ 0 ∧ x = aeval w P / aeval w Q}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    exact ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], by rw [div_add_div _ _ h1 h2]; simp; ring⟩
  mul_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    exact ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], by rw [div_mul_div_comm]; simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, h, rfl⟩
    exact ⟨-P, Q, h, by simp [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, h, rfl⟩
    by_cases hP : aeval w P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

theorem rat_eq_div : ∀ x ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w, ∃ P Q : MvPolynomial (Fin m) K',
    aeval w Q ≠ 0 ∧ x = aeval w P / aeval w Q := by
  have : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w ≤ rationalSubgroup K' w := by
    refine sup_le (fun x hx => ⟨C ⟨x, hx⟩, 1, by simp, by simp; rfl⟩) (Subfield.closure_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  exact fun x hx => this hx

theorem aeval_mem_rationalSpan (P : MvPolynomial (Fin m) K') : aeval w P ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact (le_sup_left : K' ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) c.2
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP ((le_sup_right : _ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) (Subfield.subset_closure ⟨i, rfl⟩))

theorem exists_common_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → E) (hc : ∀ k, c k ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) :
    ∃ Q : MvPolynomial (Fin m) K', aeval w Q ≠ 0 ∧ ∀ k, ∃ P : MvPolynomial (Fin m) K',
      c k * aeval w Q = aeval w P := by
  choose P Q hQ hcPQ using fun k => rat_eq_div K' w (c k) (hc k)
  refine ⟨∏ k, Q k, ?_, fun k => ⟨P k * ∏ k' ∈ Finset.univ.erase k, Q k', ?_⟩⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hQ k
  · rw [hcPQ k, map_mul, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    field_simp [hQ k]

theorem aeval_monomial_fin (N : Fin m →₀ ℕ) (c : K') :
    aeval w (monomial N c) = (c : E) * ∏ l, w l ^ N l := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem aeval_eq_sum (P : MvPolynomial (Fin m) K') :
    aeval w P = ∑ L ∈ P.support, ((P.coeff L : K') : E) * ∏ l, w l ^ L l := by
  conv_lhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl fun L _ => aeval_monomial_fin K' w L _

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
