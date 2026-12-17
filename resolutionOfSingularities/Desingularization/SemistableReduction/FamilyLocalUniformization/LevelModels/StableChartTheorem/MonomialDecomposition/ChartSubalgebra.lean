import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.MonomialDividingUniformizerPow
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

variable {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

def chartSubalgebra (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) :
    Subalgebra g.vE.integer K where
  carrier := {f | (f : Ω) ∈ C.R}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; push_cast; exact C.R.mul_mem ha hb
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; push_cast; exact C.R.add_mem ha hb
  algebraMap_mem' := fun c => by
    simp only [Set.mem_ofPred_eq]
    exact C.R.algebraMap_mem (⟨(c : g.Eb), by
      have h : g.vE (c : g.Eb) ≤ 1 := c.2
      change (w.comap (algebraMap g.Eb Ω)) (c : g.Eb) ≤ 1
      rw [hw]
      exact h⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing g.Eb w)

variable {g w}

theorem mem_chartSubalgebra_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (f : K) :
    f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C ↔ (f : Ω) ∈ C.R := Iff.rfl

theorem valuation_apply_eq_of_comap_eq (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (c : g.Eb) : g.vE c = w (algebraMap g.Eb Ω c) := by
  rw [← hw]; rfl

theorem isUnitIn_chartSubalgebra_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (f : K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) f ↔ (f : Ω) ∈ C.R ∧ w (f : Ω) = 1 := by
  constructor
  · rintro ⟨h1, h0, h2⟩
    refine ⟨h1, ?_⟩
    have h0' : (f : Ω) ≠ 0 := by simpa using h0
    have h2' : (f : Ω)⁻¹ ∈ C.R := by
      have := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_chartSubalgebra_iff hw C _).1 h2
      simpa using this
    have hp : w (f : Ω) * w (f : Ω)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0', map_one]
    refine le_antisymm (C.valuation_le_one h1) ?_
    calc (1 : ℝ≥0) = _ := hp.symm
      _ ≤ w (f : Ω) * 1 := mul_le_mul_of_nonneg_left (C.valuation_le_one h2') zero_le
      _ = _ := mul_one _
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · rintro rfl
      simp at h2
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.mem_chartSubalgebra_iff]
      push_cast
      exact C.inv_mem_of_valuation_eq_one h1 h2

theorem mem_nonunitsIn_chartSubalgebra_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart w K) (f : K) :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.chartSubalgebra g w hw C) ↔ (f : Ω) ∈ C.R ∧ w (f : Ω) < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_le_of_ne (C.valuation_le_one h1) fun h => h2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.isUnitIn_chartSubalgebra_iff hw C f).2 ⟨h1, h⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2.ne ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.isUnitIn_chartSubalgebra_iff hw C f).1 h).2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels
