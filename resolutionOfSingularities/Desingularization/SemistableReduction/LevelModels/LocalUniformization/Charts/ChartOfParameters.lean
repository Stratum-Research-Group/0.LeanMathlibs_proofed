import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartStandardPresentationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem chartExistsOfParameters_of_abhyankarInequality {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hS : ExistsSeparatingResidueBasis k Ω w) : ChartExistsOfParameters k Ω w := by
  intro K B r c s π x0 x y W hB hπ hπlt hprod hx0 hx hy hW hmax hxv hWr hr hs hdim
  obtain ⟨s', W', hW'c, hW'i, hW'sep, hW'max⟩ := hS B hB.1 hB.2.1
  have hK := hB.essFiniteType
  have hctrK : localizationAtCenterSubalgebra w B ≤ K.toSubalgebra.restrictScalars (groundValuationRing k w) := centerSubalgebra_le_restrictScalars hB.le_restrictScalars
  have h1 : s ≤ s' := hW'max s W hW hWr
  have h2 : s' ≤ residueTrdeg k (restrictValuation w K) := le_residueTrdeg hw hA hK (fun l => hctrK (hW'c l)) hW'i
  have hss : s' = s := by omega
  refine ⟨ValuationChart.mk r c s' π x0 x y W' (localizationAtCenterSubalgebra w B) ⟨B, hB, rfl⟩ hπ hπlt hprod hx0 hx hy hW'c ?_ hxv hW'i hW'sep hr
    (by rw [hss]; exact hs) (by rw [hss]; exact hdim), rfl, ?_, ⟨rfl, rfl⟩⟩
  · intro f hf hf1
    obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hmax f hf hf1
    refine ⟨ϖ, a₀, a (.inl ()), fun i => a (.inr (.inl i)), fun j => a (.inr (.inr j)), hϖ, ha₀, ha _,
      fun i => ha _, fun j => ha _, ?_⟩
    simp [maxIdealGenerators, Fintype.sum_sum_type, add_assoc]
  · exact ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
