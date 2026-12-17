import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ProductPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

theorem isOrthogonal_polynomial (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ}
    (β ρβ : Fin r → E) (hρβ : ∀ i, ρβ i ^ (p ^ a) = β i)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (g0 : indexSet j m p a → E) (hg0 : ∀ k, g0 k ^ (p ^ a) = monomialDegree u k.1 * idealWeight w k.2)
    (P : Fin r × indexSet j m p a → MvPolynomial (Fin m) K') (x0 : Fin r × indexSet j m p a) :
    ‖aeval w (P x0)‖ ≤ ‖∑ x, aeval w (P x) * (ρβ x.1 * g0 x.2)‖ := by
  set S := ∑ x, aeval w (P x) * (ρβ x.1 * g0 x.2)
  have hS : S ^ (p ^ a) = ∑ i, β i * aeval w (largeGroup u fun k => P (i, k)) := by
    rw [sum_pow_char_pow, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_productPolynomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, hρβ, hg0]; ring
  refine norm_aeval_le w hw _ (norm_nonneg _) fun L0 => ?_
  obtain ⟨i0, D0, J0⟩ := x0
  have h1 := rationalBasis_orthogonal hu a (fun D => (((P (i0, (D, J0))).coeff L0 : K') : E))
    (fun D => SetLike.coe_mem _) D0
  have h2 := hβ (fun i => largeGroup u fun k => P (i, k)) i0 (toField J0 + p ^ a • L0)
  rw [coeff_productPolynomial] at h2
  rw [← hS, norm_pow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (denominator_pos a).ne').1 (h1.trans h2)

theorem isOrthogonal_rat (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ}
    (β ρβ : Fin r → E) (hρβ : ∀ i, ρβ i ^ (p ^ a) = β i)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (g0 : indexSet j m p a → E) (hg0 : ∀ k, g0 k ^ (p ^ a) = monomialDegree u k.1 * idealWeight w k.2)
    (c : Fin r × indexSet j m p a → E) (hc : ∀ x, c x ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) (x0 : Fin r × indexSet j m p a) :
    ‖c x0‖ ≤ ‖∑ x, c x * (ρβ x.1 * g0 x.2)‖ := by
  classical
  obtain ⟨Q, hQ, hP⟩ := exists_common_denominator K' w c hc
  choose P hPc using hP
  have h := isOrthogonal_polynomial hu hw β ρβ hρβ hβ g0 hg0 P x0
  simp only [← hPc] at h
  have key : ∑ x, c x * aeval w Q * (ρβ x.1 * g0 x.2)
      = aeval w Q * ∑ x, c x * (ρβ x.1 * g0 x.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [key, norm_mul, norm_mul, mul_comm] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 hQ)

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
