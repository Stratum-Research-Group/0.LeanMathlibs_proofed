import Desingularization.SemistableReduction.OrthonormalFrames.DigitExpansionPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

theorem norm_aeval_le_norm_sum_mul_root (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ}
    (β ρβ : Fin r → E) (hρβ : ∀ i, ρβ i ^ (p ^ a) = β i)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (g0 : DigitIndex j m p a → E) (hg0 : ∀ k, g0 k ^ (p ^ a) = digitMonomial u k.1 * powerProduct w k.2)
    (P : Fin r × DigitIndex j m p a → MvPolynomial (Fin m) K') (x0 : Fin r × DigitIndex j m p a) :
    ‖aeval w (P x0)‖ ≤ ‖∑ x, aeval w (P x) * (ρβ x.1 * g0 x.2)‖ := by
  set S := ∑ x, aeval w (P x) * (ρβ x.1 * g0 x.2)
  have hS : S ^ (p ^ a) = ∑ i, β i * aeval w (digitExpansionPolynomial u fun k => P (i, k)) := by
    rw [sum_pow_char_pow, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_digitExpansionPolynomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, hρβ, hg0]; ring
  refine norm_aeval_le_of_norm_coeff_le w hw _ (norm_nonneg _) fun L0 => ?_
  obtain ⟨i0, D0, J0⟩ := x0
  have h1 := norm_pow_le_norm_sum_digitMonomial_mul_pow hu a (fun D => (((P (i0, (D, J0))).coeff L0 : K') : E))
    (fun D => SetLike.coe_mem _) D0
  have h2 := hβ (fun i => digitExpansionPolynomial u fun k => P (i, k)) i0 (exponentFinsupp J0 + p ^ a • L0)
  rw [coeff_digitExpansionPolynomial] at h2
  rw [← hS, norm_pow] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (zero_lt_pow_char a).ne').1 (h1.trans h2)

theorem norm_le_norm_sum_mul_root_of_mem_adjoinSubfield (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ i, ‖w i‖ ≤ 1) {a r : ℕ}
    (β ρβ : Fin r → E) (hρβ : ∀ i, ρβ i ^ (p ^ a) = β i)
    (hβ : ∀ A : Fin r → MvPolynomial (Fin m) K', ∀ i I,
      ‖(((A i).coeff I : K') : E)‖ ≤ ‖∑ i', β i' * aeval w (A i')‖)
    (g0 : DigitIndex j m p a → E) (hg0 : ∀ k, g0 k ^ (p ^ a) = digitMonomial u k.1 * powerProduct w k.2)
    (c : Fin r × DigitIndex j m p a → E) (hc : ∀ x, c x ∈ Desingularization.SemistableReduction.AffinoidFrames.adjoinSubfield K' w) (x0 : Fin r × DigitIndex j m p a) :
    ‖c x0‖ ≤ ‖∑ x, c x * (ρβ x.1 * g0 x.2)‖ := by
  classical
  obtain ⟨Q, hQ, hP⟩ := exists_common_denominator K' w c hc
  choose P hPc using hP
  have h := norm_aeval_le_norm_sum_mul_root hu hw β ρβ hρβ hβ g0 hg0 P x0
  simp only [← hPc] at h
  have hsum : ∑ x, c x * aeval w Q * (ρβ x.1 * g0 x.2)
      = aeval w Q * ∑ x, c x * (ρβ x.1 * g0 x.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, norm_mul, norm_mul, mul_comm] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.2 hQ)

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
