import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRingValuationEstimates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionOfNear
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RingBallSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_le_norm_eval₂_of_isGaussTuple (R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (M : IntermediateField k Ω) {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) M.val b 1) (Q : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hQM : ∀ f, Q f ∈ M) (p : MvPolynomial (Fin N) R)
    (d : Fin N →₀ ℕ) : ‖Q (p.coeff d)‖ ≤ ‖eval₂ (Q : R →+* Ω) b p‖ := by
  let ι : R →+* M := (Q : R →+* Ω).codRestrict M.toSubfield fun f => hQM f
  have h := hb.2 (MvPolynomial.map ι p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h
  have e : (M.val : M →+* Ω).comp ι = (Q : R →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  have h' : ‖Q (p.coeff d)‖₊ ≤ ‖eval₂ (Q : R →+* Ω) b p‖₊ := h
  exact_mod_cast h'

theorem norm_prod_pow_eq_one {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i, b i ^ d i‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by rw [norm_pow, hb i, one_pow]

theorem norm_eval₂_le_one_of_norm_coeff_le_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ ≤ 1) : ‖eval₂ Q b p‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]
  exact h d

theorem norm_eval₂_lt_one_of_norm_coeff_lt_one {R : Type*} [CommRing R] {N : ℕ} {b : Fin N → Ω} (hb : ∀ i, ‖b i‖ = 1) (Q : R →+* Ω)
    (p : MvPolynomial (Fin N) R) (h : ∀ d, ‖Q (p.coeff d)‖ < 1) : ‖eval₂ Q b p‖ < 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine MonomialElements.norm_sum_lt_one _ _ fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one hb d, mul_one]
  exact h d

theorem norm_eq_one_of_isGaussTuple {K : IntermediateField k Ω} {Q : K →ₐ[k] Ω} {N : ℕ} {b : Fin N → Ω}
    (hb : IsGaussTuple (normValuation Ω) Q b 1) (i : Fin N) : ‖b i‖ = 1 := by
  have h := hb.1 i
  have h2 : ‖b i‖₊ = 1 := h
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h2
  simpa using this

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTupleNorms
