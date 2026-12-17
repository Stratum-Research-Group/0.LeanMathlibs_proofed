import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegral
import Desingularization.Statements

namespace Desingularization.SemistableReduction.SchemeModels.Normalization

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open Desingularization.SemistableReduction.BallPresentations

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (h : R' ∈ LogRegularModels.spec R)
    (hd : LogRegularModels.Dominates R' R) : R' = R := by
  refine le_antisymm (fun y hy => ?_) hd.1
  obtain ⟨-, -, hy'⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 h
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hy' y hy
  have hbR : _root_.Desingularization.LogRegularModels.IsUnitIn R b := by
    by_contra hn
    exact (hd.2 ⟨hb, hn⟩).2 hu
  rw [div_eq_mul_inv]
  exact mul_mem ha hbR.2.2

end Desingularization.SemistableReduction.SchemeModels.Normalization

