import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDomination
import Desingularization.Statements

namespace Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational
open Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

open NonUnits

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (h1 : R' ∈ _root_.Desingularization.LogRegularModels.spec R)
    (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R) : R' = R :=
  (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 h1).1 h2.1).unique
    ⟨h1, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl R'⟩ ⟨Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hR, h2⟩

theorem eq_of_mem_spec_of_le_of_dominates {T R' Q : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec T) (hTQ : T ≤ Q) (hd : _root_.Desingularization.LogRegularModels.Dominates R' Q)
    (hQ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Q) : R' = Q :=
  eq_of_mem_spec_of_dominates hQ (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hR' hTQ hd.1) hd

theorem subset_spanIn_singleton_of_dominates {Q R' : Subalgebra k K} (hQ : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Q) (hd : _root_.Desingularization.LogRegularModels.Dominates R' Q) {J : Set K}
    {t j : K} (ht : t ∈ J) (hj : j ∈ J) (hj0 : j ≠ 0) (hJQ : J ⊆ _root_.Desingularization.LogRegularModels.spanIn Q {t})
    (hJR : J ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {j}) : J ⊆ _root_.Desingularization.LogRegularModels.spanIn Q {j} := by
  obtain ⟨w, hw, ejw⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1 (hJQ hj)
  obtain ⟨u, hu, etu⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1 (hJR ht)
  have hwu : w * u = 1 := by
    have e : j = (w * u) * j := by rw [mul_assoc, ← etu, ← ejw]
    exact mul_right_cancel₀ hj0 (e.symm.trans (one_mul j).symm)
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hwu
  have hwinv : w⁻¹ = u := (eq_inv_of_mul_eq_one_right hwu).symm
  have hwU : _root_.Desingularization.LogRegularModels.IsUnitIn Q w := by
    by_contra hn
    have hn' := (hd.2 ⟨hw, hn⟩).2
    exact hn' ⟨hd.1 hw, hw0, hwinv ▸ hu⟩
  intro f hf
  obtain ⟨c, hc, rfl⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.1 (hJQ hf)
  refine _root_.Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits.mem_spanIn_singleton.2 ⟨c * w⁻¹, mul_mem hc hwU.2.2, ?_⟩
  rw [ejw]
  field_simp

end Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational

