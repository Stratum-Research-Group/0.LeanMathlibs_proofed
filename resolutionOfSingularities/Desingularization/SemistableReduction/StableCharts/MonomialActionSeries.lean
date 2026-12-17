import Desingularization.SemistableReduction.StableCharts.NormalizedParameterNorm
import Desingularization.SemistableReduction.StableCharts.AppendSlope
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions.MonomialActionSeries
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem isAdmissible_restrictPoint_span_lt_one (C : MonomialChart (normValuation Ω) K) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {r : chartSubring C | restrict (normValuation Ω) K (r : K) < 1}) (restrictPoint K.val (chartSubring C)) := by
  have hval : ∀ r : chartSubring C, restrictPoint K.val (chartSubring C) r = ((r : K) : Ω) := fun _ => rfl
  refine ⟨fun r => by rw [hval]; exact norm_le_one_of_mem_localRing C r.2, fun r hr => ?_⟩
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rw [hval]
    have h1 : Desingularization.restrict (normValuation Ω) K (x : K) < 1 := hx
    have h2 := NNReal.coe_lt_coe.2 h1
    simpa [Desingularization.restrict, normValuation, NormedField.valuation_apply] using h2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have hx1 : ‖restrictPoint K.val (chartSubring C) x‖ ≤ 1 := by rw [hval]; exact norm_le_one_of_mem_localRing C x.2
    calc ‖restrictPoint K.val (chartSubring C) x‖ * ‖restrictPoint K.val (chartSubring C) y‖ ≤ 1 * ‖restrictPoint K.val (chartSubring C) y‖ :=
          mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem exists_hasSum_evalPoint_of_isMonomialActionExtension (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) {e : ℕ} {ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {C C' : MonomialChart (normValuation Ω) K}
    {ν : chartSubring C'} {T : (MvPolynomial (Fin e) (chartSubring C') →+* Ω) → (chartSubring C →+* Ω)} (h : IsMonomialActionExtension ℓ C C' ν T) (b : chartSubring C) :
    ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ K.toSubfield.topologicalClosure) ∧
      ∀ σ : Fin e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (T (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring C')) σ) b) := by
  let b' : chartSubring C' := ⟨(b : K), h.le.1.1 b.2⟩
  have hf := h.hf b b' rfl
  rw [ProductChartPushforward.maximalIdealMvPolynomial_eq_map_span] at hf
  obtain ⟨c, hc, hsum⟩ := hT (chartSubring C') (Ideal.span {r : chartSubring C' | restrict (normValuation Ω) K (r : K) < 1}) Ω e
    (fun π => T π b) (MvPolynomial.C b') hf
  have hπ₀ := isAdmissible_restrictPoint_span_lt_one C'
  let E := K.toSubfield.topologicalClosure
  refine ⟨c (restrictPoint K.val (chartSubring C')), (hsum _ hπ₀).2.1, fun d => ?_, fun σ hσ => (hsum _ hπ₀).2.2 σ hσ⟩
  exact ProductChartPushforward.isHenselianFunctionWithResidue_apply_mem_of_isClosed (hc d) E (Subfield.isClosed_topologicalClosure _) _ hπ₀
    (fun z => Subfield.le_topologicalClosure _ (z : K).2)

theorem prod_const_mul_pow_eq_pow_degree_mul {e : ℕ} (ν : Ω) (s : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (ν * s i) ^ d i = ν ^ d.degree * ∏ i, s i ^ d i := by
  rw [Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions.MonomialActionSeries
