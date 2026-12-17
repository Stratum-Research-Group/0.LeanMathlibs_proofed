import Desingularization.LogResolution.StableChartRefinement.NormalizedParameterBounds
import Desingularization.LogResolution.StableChartRefinement.CoordinateTuple
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.SeriesExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem isAdmissible_span_restrict_lt_one (C : ValuationChart (normValuation Ω) K) :
    Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {r : centerSubring C | restrict (normValuation Ω) K (r : K) < 1}) (restrictPoint K.val (centerSubring C)) := by
  have hval : ∀ r : centerSubring C, restrictPoint K.val (centerSubring C) r = ((r : K) : Ω) := fun _ => rfl
  refine ⟨fun r => by rw [hval]; exact norm_le_one_of_mem_centerRing C r.2, fun r hr => ?_⟩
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
    have hx1 : ‖restrictPoint K.val (centerSubring C) x‖ ≤ 1 := by rw [hval]; exact norm_le_one_of_mem_centerRing C x.2
    calc ‖restrictPoint K.val (centerSubring C) x‖ * ‖restrictPoint K.val (centerSubring C) y‖ ≤ 1 * ‖restrictPoint K.val (centerSubring C) y‖ :=
          mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem exists_tendsto_hasSum_evalPoint (hT : PresentedFunctionTateExpansion.{u}) {e : ℕ} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {C C' : ValuationChart (normValuation Ω) K}
    {ν : centerSubring C'} {T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)} (h : IsHenselianLetterExtension ℓ C C' ν T) (b : centerSubring C) :
    ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ K.toSubfield.topologicalClosure) ∧
      ∀ σ : Fin e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (T (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C')) σ) b) := by
  let b' : centerSubring C' := ⟨(b : K), h.le.1.1 b.2⟩
  have hf := h.hf b b' rfl
  rw [PushedFamilies.maximalIdealMvPolynomial_eq_map_span] at hf
  obtain ⟨c, hc, hsum⟩ := hT (centerSubring C') (groundIn ℓ.gr (centerSubring C')) (Ideal.span {r : centerSubring C' | restrict (normValuation Ω) K (r : K) < 1}) Ω e
    (fun π => T π b) (MvPolynomial.C b') hf
  have hπ₀ := isAdmissible_span_restrict_lt_one C'
  let E := K.toSubfield.topologicalClosure
  refine ⟨c (restrictPoint K.val (centerSubring C')), (hsum _ hπ₀).2.1, fun d => ?_, fun σ hσ => (hsum _ hπ₀).2.2 σ hσ⟩
  exact PushedFamilies.apply_mem_of_isClosed_subfield (hc d) E (Subfield.isClosed_topologicalClosure _) _ hπ₀
    (fun z => Subfield.le_topologicalClosure _ (z : K).2)

theorem prod_mul_pow_eq_pow_degree_mul {e : ℕ} (ν : Ω) (s : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (ν * s i) ^ d i = ν ^ d.degree * ∏ i, s i ^ d i := by
  rw [Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GenericSolutions.SeriesExpansion
