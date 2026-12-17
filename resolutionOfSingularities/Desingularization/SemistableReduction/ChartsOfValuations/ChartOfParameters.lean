import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem chartExistsOfParameters_of_abhyankarInequality {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hS : ExistsSeparatingResidueBasis k Ω w) : ChartExistsOfParameters k Ω w := by
  intro K B r c s x y W hB hx hy hW hmax hxv hWr hr hs hdim
  obtain ⟨s', W', hW'c, hW'i, hW'sep, hW'max⟩ := hS B hB.1 hB.2.1
  have hK := hB.essFiniteType
  have hctrK : localizationAtCenterSubalgebra w B ≤ K.toSubalgebra := localizationAtCenterSubalgebra_le_intermediateField hB.le_toSubalgebra
  have h1 : s ≤ s' := hW'max s W hW hWr
  have h2 : s' ≤ Desingularization.residueTrdeg k (Desingularization.restrict w K) :=
    le_resTrdeg_of_resIndep hw hA hK (fun l => hctrK (hW'c l)) hW'i
  have hss : s' = s := by omega
  refine ⟨MonomialChart.mk r c s' x y W' (localizationAtCenterSubalgebra w B) ⟨B, hB, rfl⟩ hx hy hW'c ?_ hxv hW'i hW'sep hr
    (by rw [hss]; exact hs) (by rw [hss]; exact hdim), rfl, ?_⟩
  · intro f hf hf1
    obtain ⟨a, ha, rfl⟩ := hmax f hf hf1
    refine ⟨fun i => a (.inl i), fun j => a (.inr j), fun i => ha _, fun j => ha _, ?_⟩
    simp [Fintype.sum_sum_type]
  · exact ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩

end Desingularization.SemistableReduction.Charts
