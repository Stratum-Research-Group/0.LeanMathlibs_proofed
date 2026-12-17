import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartFrame
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GaussEvaluations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_eq_eval_div_eval_of_mem_sup_adjoin {K : IntermediateField k Ω} {a f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval a ≠ 0 ∧
      f = P.eval a / Q.eval a := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := {a})] at hf
  have hf' : f ∈ K⟮a⟯ := hf
  obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 hf'
  by_cases h0 : (s.map (algebraMap K Ω)).eval a = 0
  · refine ⟨0, 1, fun i => by simp, fun i => ?_, by simp, ?_⟩
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map,
        ← Polynomial.eval_map, h0]
      simp
  · refine ⟨r.map (algebraMap K Ω), s.map (algebraMap K Ω), fun i => ?_, fun i => ?_, h0, ?_⟩
    · rw [Polynomial.coeff_map]; exact (r.coeff i).2
    · rw [Polynomial.coeff_map]; exact (s.coeff i).2
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map,
        ← Polynomial.eval_map]

theorem isAdaptedMonomial_unit_mul {L : IntermediateField k Ω} {C' : ValuationChart w L} {m e : Ω} (hm : C'.IsAdaptedMonomial m) (he : e ∈ C'.R)
    (he1 : w e = 1) : C'.IsAdaptedMonomial (e * m) := by
  refine ⟨(C'.isMonomial_of_valuation_eq_one he he1).mul hm.1, fun h1 => ?_, fun h1 => ?_⟩
  · rw [map_mul, he1, one_mul] at h1
    exact mul_mem he (hm.2.1 h1)
  · rw [map_mul, he1, one_mul] at h1
    exact ValuationChart.IsGroundMaximalIdealMultiple.mul_left he (hm.2.2 h1)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GaussEvaluations
