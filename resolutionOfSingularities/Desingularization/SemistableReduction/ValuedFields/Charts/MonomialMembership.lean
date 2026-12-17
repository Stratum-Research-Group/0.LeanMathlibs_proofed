import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.MonomialQuotients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.Monomials
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

variable {C C' : MonomialChart w K}

theorem monomial_mem_localization (hLE : C.Dominates C') {ψ : Ω} (h : C.IsContainedInFull ψ) : C'.IsContainedInFull ψ := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := h
  exact ⟨ϖ, hϖ, g, hLE.le hg, rfl⟩

theorem center_le_of_mem (hLE : C.Dominates C') {ψ : Ω} (h : C.HasCenterOn ψ) : C'.HasCenterOn ψ :=
  ⟨hLE.mono h.1, fun h1 => hLE.le (h.2.1 h1), fun h1 => monomial_mem_localization hLE (h.2.2 h1)⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.Monomials

namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.Monomials

theorem monomial_mem_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] (_hw : ValuedFieldExtensions.trivialValuation k Ω w) : IsMonomialValuation k Ω w := by
  intro K C
  exact ⟨fun b hb ϖ hϖ0 hϖ1 => div_mem C hb hϖ0 hϖ1,
    fun C' hLE => ⟨fun ψ => monomial_mem_localization hLE, fun ψ => center_le_of_mem hLE⟩⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
