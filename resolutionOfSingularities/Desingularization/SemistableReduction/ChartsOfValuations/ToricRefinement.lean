import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.SameTranscendenceDegree.ChartTransfer
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem toricRefinement_of_existsToricRefinement {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hT : ExistsToricRefinement k Ω w) (hM : ChartMonomialProperties k Ω w) : Desingularization.SemistableReduction.GoodCharts.ToricRefinement k Ω w := by
  intro K C Ψ hΨ
  obtain ⟨C', hLE, hS, -, -, -, -, -⟩ := hT K C Ψ hΨ
  have h4 := (hM K C).2.2.2 C' hLE
  exact ⟨C', hLE.localRing_le, hS, fun g hg => hLE.isMonomial hg, h4.1, h4.2, fun A hA => hA.of_isDominatedBy hLE⟩

end Desingularization.SemistableReduction.Charts
