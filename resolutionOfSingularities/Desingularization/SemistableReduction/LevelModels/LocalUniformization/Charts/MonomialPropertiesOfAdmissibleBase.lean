import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.BoundaryCoordPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

variable {C C' : ValuationChart w K}

theorem isGroundMaximalIdealMultiple_of_isRefinedBy (hLE : C.IsRefinedBy C') {ψ : Ω} (h : C.IsGroundMaximalIdealMultiple ψ) : C'.IsGroundMaximalIdealMultiple ψ := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := h
  exact ⟨ϖ, hϖ, g, hLE.ring_le hg, rfl⟩

theorem isAdaptedMonomial_of_isRefinedBy (hLE : C.IsRefinedBy C') {ψ : Ω} (h : C.IsAdaptedMonomial ψ) : C'.IsAdaptedMonomial ψ :=
  ⟨hLE.isMonomial h.1, fun h1 => hLE.ring_le (h.2.1 h1), fun h1 => isGroundMaximalIdealMultiple_of_isRefinedBy hLE (h.2.2 h1)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdaptedMonomials

theorem monomialProperties_of_isAdmissibleBase {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (_hw : HenselianValuations.IsAdmissibleBase k Ω w) : MonomialProperties k Ω w := by
  intro K C
  exact ⟨fun b hb ϖ hϖ0 hϖ1 => exists_pow_div_eq_mul_mem C hb hϖ0 hϖ1,
    fun C' hLE => ⟨fun ψ => isGroundMaximalIdealMultiple_of_isRefinedBy hLE, fun ψ => isAdaptedMonomial_of_isRefinedBy hLE⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
