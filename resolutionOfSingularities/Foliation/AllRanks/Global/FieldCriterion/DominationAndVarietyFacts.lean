import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.Compat.Algebra.AwayLocalization

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

section gen
variable {k K₀ : Type u} [Field k] [Field K₀] [Algebra k K₀]

theorem isNormalVariety_of_isNormalizedBlowupModel' [Desingularization.PerfectBaseField k] {X W : Model k K₀} {π : IdealSheaf k K₀} (hX : IsNormalVariety X) (h : IsNormalizedBlowupModel X π W) :
    IsNormalVariety W := by
  obtain ⟨J, hJ, -, rfl, -⟩ := h
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1

theorem exists_dominated_of_mem_nbl' {W : Model k K₀} {J : IdealSheaf k K₀} {R : Subalgebra k K₀} (hR : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
  exact ⟨R₀, hR₀, hdom⟩

theorem isUnitIn_quotient_of_spanIn_eq' {R : Subalgebra k K₀} {g h : K₀} (hg : g ≠ 0) (hh : h ≠ 0)
    (he : spanIn R {g} = spanIn R {h}) : IsUnitIn R (h / g) := by
  have h1 : h ∈ spanIn R {g} := by
    rw [he]; exact Submodule.subset_span rfl
  have h2 : g ∈ spanIn R {h} := by
    rw [← he]; exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
  have ea : h / g = (a : K₀) := by
    rw [← ha, Subalgebra.smul_def, smul_eq_mul]; field_simp
  have eb : (h / g)⁻¹ = (b : K₀) := by
    rw [inv_div, ← hb, Subalgebra.smul_def, smul_eq_mul]; field_simp
  exact ⟨ea ▸ a.2, div_ne_zero hh hg, eb ▸ b.2⟩

end gen

end Foliation.AllRanks.Global.FieldCriterion
