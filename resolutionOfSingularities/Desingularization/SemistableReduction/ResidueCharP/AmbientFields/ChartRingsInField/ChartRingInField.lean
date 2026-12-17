import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.MonomialDecomposition.DivisorOfMonomialAlgClosed
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

variable {kk : Type u} [Field kk] (g : RankOneBase kk) {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] (w : Valuation Ω ℝ≥0)

theorem algebraMap_mem_subalgebra_of_valuation_le_one {K : Type u} [Field K] [Algebra g.Eb K] (R' : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) :
    algebraMap g.Eb K c ∈ R' :=
  R'.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_pow_le_of_lt_one {a b : ℝ≥0} (ha : a < 1) (hb : b ≠ 0) : ∃ M : ℕ, a ^ M ≤ b := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hb) ha
  exact ⟨M, hM.le⟩

def chartRingInField (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) :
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
      exact h⟩ : groundValuationRing g.Eb w)

variable {g w}

theorem mem_chartRingInField_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) (f : K) :
    f ∈ chartRingInField g w hw C ↔ (f : Ω) ∈ C.R := Iff.rfl

theorem valuation_eq_valuation_algebraMap (hw : w.comap (algebraMap g.Eb Ω) = g.vE) (c : g.Eb) : g.vE c = w (algebraMap g.Eb Ω c) := by
  rw [← hw]; rfl

theorem isUnitIn_chartRingInField_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) (f : K) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (chartRingInField g w hw C) f ↔ (f : Ω) ∈ C.R ∧ w (f : Ω) = 1 := by
  constructor
  · rintro ⟨h1, h0, h2⟩
    refine ⟨h1, ?_⟩
    have h0' : (f : Ω) ≠ 0 := by simpa using h0
    have h2' : (f : Ω)⁻¹ ∈ C.R := by
      have := (mem_chartRingInField_iff hw C _).1 h2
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
    · rw [mem_chartRingInField_iff]
      push_cast
      exact C.inv_mem_of_valuation_eq_one h1 h2

theorem mem_nonunitsIn_chartRingInField_iff (hw : w.comap (algebraMap g.Eb Ω) = g.vE) {K : IntermediateField g.Eb Ω} (C : ValuationChart w K) (f : K) :
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (chartRingInField g w hw C) ↔ (f : Ω) ∈ C.R ∧ w (f : Ω) < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_le_of_ne (C.valuation_le_one h1) fun h => h2 ((isUnitIn_chartRingInField_iff hw C f).2 ⟨h1, h⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2.ne ((isUnitIn_chartRingInField_iff hw C f).1 h).2⟩

end Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
