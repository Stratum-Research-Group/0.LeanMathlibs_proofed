import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.NormalizedParameterBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricShift
open Set MvPolynomial IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem isAdmissiblePoint_restrictPoint_chartSubring (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Ideal.span {r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C | Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K (r : K) < 1}) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C)) := by
  have hval : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) r = ((r : K) : Ω) := fun _ => rfl
  refine ⟨fun r => by rw [hval]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_le_one_of_mem_valuationChart C r.2, fun r hr => ?_⟩
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rw [hval]
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K (x : K) < 1 := hx
    have h2 := NNReal.coe_lt_coe.2 h1
    simpa [Desingularization.SemistableReduction.TerminalPresentations.restrictValuation, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation, NormedField.valuation_apply] using h2
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    have hx1 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) x‖ ≤ 1 := by rw [hval]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_le_one_of_mem_valuationChart C x.2
    calc ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) x‖ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) y‖ ≤ 1 * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) y‖ :=
          mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

theorem exists_hasSum_expansion_evalPoint (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianIsRestrictedPowerSeries.{u}) {e : ℕ} {ℓ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω e} {C C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K}
    {ν : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C'} {T : (MvPolynomial (Fin e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C') →+* Ω) → (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C →+* Ω)} (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianLetterExtension ℓ C C' ν T) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C) :
    ∃ c : (Fin e →₀ ℕ) → Ω, Tendsto c cofinite (𝓝 0) ∧ (∀ d, c d ∈ K.toSubfield.topologicalClosure) ∧
      ∀ σ : Fin e → Ω, (∀ i, ‖σ i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, σ i ^ d i) (T (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C')) σ) b) := by
  let b' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C' := ⟨(b : K), h.le.1.1 b.2⟩
  have hf := h.hf b b' rfl
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.extendedMaximalIdeal_eq_map_span] at hf
  obtain ⟨c, hc, hsum⟩ := hT (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C') (Ideal.span {r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C' | Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K (r : K) < 1}) Ω e
    (fun π => T π b) (MvPolynomial.C b') hf
  have hπ₀ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion.isAdmissiblePoint_restrictPoint_chartSubring C'
  let E := K.toSubfield.topologicalClosure
  refine ⟨c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring C')), (hsum _ hπ₀).2.1, fun d => ?_, fun σ hσ => (hsum _ hπ₀).2.2 σ hσ⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.henselianFunction_apply_mem_of_isClosed (hc d) E (Subfield.isClosed_topologicalClosure _) _ hπ₀
    (fun z => Subfield.le_topologicalClosure _ (z : K).2)

theorem prod_mul_pow_eq_pow_degree_mul {e : ℕ} (ν : Ω) (s : Fin e → Ω) (d : Fin e →₀ ℕ) :
    ∏ i, (ν * s i) ^ d i = ν ^ d.degree * ∏ i, s i ^ d i := by
  rw [Finsupp.degree_eq_sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PolydiscExpansion
