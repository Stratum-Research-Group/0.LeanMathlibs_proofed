import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem localMonomializationGaussExtension_of_productChartsCofinal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hC : ProductChartsCofinal k Ω w) (hE : ExpNegEpsLEOfProductChart k Ω w) (hP : ExistsProductChartSeeingMonomials k Ω w) : Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationGaussExtension k Ω w := by
  intro K a hK hG hLocalUniformization
  obtain ⟨A, hA, -⟩ := exists_isAffineModel_forall_mem hw K hK ∅ (by simp)
  obtain ⟨C₀, -, -⟩ := hLocalUniformization A hA ∅ (by simp)
  refine ⟨fun A' hA' Ψ hΨ => ?_, ?_⟩
  · obtain ⟨C, C', -, -, hD, hS⟩ := hC K a hG hLocalUniformization C₀ A' hA' Ψ hΨ
    exact ⟨C', hD, hS⟩
  · rintro ⟨C, hC0⟩
    obtain ⟨C', hprod, -⟩ := hP K C a hG ∅
    exact ⟨C', lt_of_lt_of_le hC0 (hE K a hG hLocalUniformization C C' hprod)⟩

end Desingularization.SemistableReduction.Charts
