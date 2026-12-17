import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PolynomialGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
open Polynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PolynomialGaussNorm
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_mul_pow_le_norm_eval_of_isGaussTuple {F : IntermediateField k Ω} {u : Ω} {ρ : ℝ≥0} (hG : IsGaussTuple (normValuation Ω) F.val ![u] ![ρ])
    (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ F) (i : ℕ) : ‖P.coeff i‖ * (ρ : ℝ) ^ i ≤ ‖P.eval u‖ := by
  classical
  by_cases hi : i ≤ P.natDegree
  · let cF : ℕ → F := fun j => ⟨P.coeff j, hP j⟩
    let p : MvPolynomial (Fin 1) F :=
      ∑ j ∈ Finset.range (P.natDegree + 1), MvPolynomial.monomial (Finsupp.single 0 j) (cF j)
    have hev : MvPolynomial.eval₂ (F.val : F →+* Ω) ![u] p = P.eval u := by
      rw [eval_eq_sum_range, MvPolynomial.eval₂_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
      rfl
    have hc : p.coeff (Finsupp.single 0 i) = cF i := by
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro j _ hj
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro h
        exact hj (Finsupp.single_injective 0 h)
      · intro h
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
    have h := hG.2 p (Finsupp.single 0 i)
    rw [hc, hev, Fin.prod_univ_one, Finsupp.single_eq_same] at h
    simp only [Matrix.cons_val_zero, NormedField.valuation_apply] at h
    have h' := NNReal.coe_le_coe.2 h
    simpa using h'
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), norm_zero, zero_mul]
    exact norm_nonneg _

end PolynomialGaussNorm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
