import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.LocalUniformizationReductions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem localUniformizationGaussExtension_of_productChartsCofinal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
    (hC : ProductChartsCofinal k Ω w) (hE : ExpNegEpsMonotoneInGaussExtension k Ω w) (hP : ExistsProductChart k Ω w) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.LocalUniformizationGaussExtension k Ω w := by
  intro K a hK hG hLocalUniformization
  obtain ⟨A, hA, -⟩ := exists_isAffineModel K hK ∅ (by simp)
  obtain ⟨C₀, -, -⟩ := hLocalUniformization A hA ∅ (by simp)
  refine ⟨fun A' hA' Ψ hΨ => ?_, ?_⟩
  · obtain ⟨C, C', -, -, hD, hS⟩ := hC K a hG hLocalUniformization C₀ A' hA' Ψ hΨ
    exact ⟨C', hD, hS⟩
  · rintro ⟨C, hC0⟩
    obtain ⟨C', hprod, -⟩ := hP K C a hG ∅
    exact ⟨C', lt_of_lt_of_le hC0 (hE K a hG hLocalUniformization C C' hprod)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
