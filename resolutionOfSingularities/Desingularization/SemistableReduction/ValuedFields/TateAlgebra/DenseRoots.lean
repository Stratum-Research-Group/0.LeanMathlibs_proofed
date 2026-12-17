import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.OrthogonalRational
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

theorem denseRange_root (hu : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsOrthogonalBasis p u) {a r : ℕ}
    (β ρβ : Fin r → E) (hρβ : ∀ i, ρβ i ^ (p ^ a) = β i)
    (g0 : indexSet j m p a → E) (hg0 : ∀ k, g0 k ^ (p ^ a) = monomialDegree u k.1 * idealWeight w k.2) (y : E)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ (A : Fin r → MvPolynomial (Fin m) K') (h : MvPolynomial (Fin m) K'),
      ‖aeval w h‖ = 1 ∧ ‖y ^ (p ^ a) - ∑ i, β i * aeval w (A i) / aeval w h‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ c : Fin r × indexSet j m p a → E, (∀ x, c x ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.Rationality K' w) ∧
      ‖y - ∑ x, c x * (ρβ x.1 * g0 x.2)‖ < ε := by
  intro ε hε
  obtain ⟨A, h, hh, hA⟩ := hy (ε ^ (p ^ a)) (by positivity)
  have hH : aeval w h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh
  choose c hcR hc using fun i => polynomial_mem_span_rat w hu a (A i * h ^ (p ^ a - 1))
  refine ⟨fun x => c x.1 x.2 / aeval w h, fun x => div_mem (hcR _ _) (aeval_mem_rationalSpan K' w h), ?_⟩
  set z := ∑ x : Fin r × indexSet j m p a, c x.1 x.2 / aeval w h * (ρβ x.1 * g0 x.2)
  have hz : z ^ (p ^ a) = ∑ i, β i * aeval w (A i) / aeval w h := by
    rw [sum_pow_char_pow, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 := hc i
    rw [map_mul, map_pow] at e1
    have e2 : aeval w (A i) = (∑ k, monomialDegree u k.1 * idealWeight w k.2 * c i k ^ (p ^ a)) / aeval w h ^ (p ^ a - 1) := by
      rw [← e1]; field_simp
    rw [e2]
    have hq : aeval w h ^ (p ^ a) = aeval w h ^ (p ^ a - 1) * aeval w h := by
      rw [← pow_succ, Nat.sub_add_cancel (denominator_pos a)]
    simp only [mul_pow, div_pow, hρβ, hg0, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq]; field_simp
  have h1 : ‖y - z‖ ^ (p ^ a) < ε ^ (p ^ a) := by
    rw [← norm_pow, sub_pow_char_pow, hz]; exact hA
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (denominator_pos a).ne').1 h1

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
