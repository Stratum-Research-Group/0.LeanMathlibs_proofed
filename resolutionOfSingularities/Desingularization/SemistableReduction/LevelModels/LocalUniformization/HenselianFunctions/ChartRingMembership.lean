import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowDivByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsPowDivByMonomial_of_monomialProperties (hM : MonomialProperties k Ω (normValuation Ω)) : ExistsPowDivByMonomial k Ω := by
  intro L C z μ hz hzF hμ
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := hzF
  by_cases h0 : ϖ = 0
  · exact ⟨1, one_pos, by rw [h0, map_zero, zero_mul, pow_one, zero_div]; exact C.R.zero_mem⟩
  · obtain ⟨N, g', hg', hN⟩ := (hM L C).1 μ hμ ϖ h0 hϖ
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have e : (algebraMap k Ω ϖ * g) ^ (N + 1) / μ
        = (algebraMap k Ω ϖ * g) * g ^ N * (algebraMap k Ω ϖ ^ N / μ) := by
      rw [pow_succ, mul_pow]; ring
    rw [e, hN]
    exact mul_mem (mul_mem hz (pow_mem hg N))
      (mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one _ hϖ.le) hg')

theorem memChartRingOfMemHenselization_of_chartRingsNormal (hN : ChartRingsNormal k Ω (normValuation Ω)) (hPH : HenselizationHasPrimitiveHenselRoot k Ω (normValuation Ω)) : MemChartRingOfMemHenselization k Ω := by
  intro K C f hfK hf
  obtain ⟨G, θ₀, θ, hH, hK, -, hc⟩ := hPH K C {f} (by simpa using hf)
  obtain ⟨hGm, hGc, -, hG0, -, -⟩ := hH
  have hKK : K ⊔ k⟮θ⟯ = K := by
    rw [← hK]
    refine sup_eq_left.2 (adjoin_le_iff.2 ?_)
    simpa using hfK
  have hθK : θ ∈ K := by
    have h : θ ∈ K ⊔ k⟮θ⟯ := (le_sup_right : k⟮θ⟯ ≤ K ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ)
    rwa [hKK] at h
  have hint : IsIntegral C.R θ := by
    have hl : G ∈ Polynomial.lifts (algebraMap C.R Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨G.coeff n, hGc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hGm
    exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact hG0⟩
  have hθR : θ ∈ C.R := hN K C θ hθK hint
  have h1 := hc f (by rw [hKK]; exact hfK) hf
  have h2 : C.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {θ} = C.R :=
    sup_eq_left.2 (Algebra.adjoin_le (by simpa using hθR))
  rw [h2] at h1
  have h3 : f ∈ localizationAtCenterSubalgebra (normValuation Ω) C.R := h1
  rwa [C.centerSubalgebra_ring] at h3

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
