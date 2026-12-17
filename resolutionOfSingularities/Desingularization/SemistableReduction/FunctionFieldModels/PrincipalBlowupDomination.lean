import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
namespace Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

namespace NonUnits

theorem mem_spanIn_singleton {L : Subalgebra k K} {x g : K} : x ∈ Desingularization.LogRegularModels.spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem add_mem_nonU {L : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra L) {x y : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits L)
    (hy : y ∈ Desingularization.LogRegularModels.nonUnits L) : x + y ∈ Desingularization.LogRegularModels.nonUnits L := by
  rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hL]
  change _ ∈ Submodule.span L (Desingularization.LogRegularModels.nonUnits L)
  exact add_mem (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonU {L : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra L) {r x : K} (hr : r ∈ L)
    (hx : x ∈ Desingularization.LogRegularModels.nonUnits L) : r * x ∈ Desingularization.LogRegularModels.nonUnits L := by
  rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hL]
  change _ ∈ Submodule.span L (Desingularization.LogRegularModels.nonUnits L)
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mul_mem_span hr (Submodule.subset_span hx)

theorem zero_mem_nonU (L : Subalgebra k K) : (0 : K) ∈ Desingularization.LogRegularModels.nonUnits L := ⟨zero_mem _, fun h => h.2.1 rfl⟩

end NonUnits
open Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.NonUnits

theorem exists_mem_spanIn_eq_singleton_of_principal {L : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra L) {T : Set K} (hT : T ⊆ L) {g : K}
    (hg : g ≠ 0) (h : Desingularization.LogRegularModels.spanIn L T = Desingularization.LogRegularModels.spanIn L {g}) : ∃ t ∈ T, t ≠ 0 ∧ Desingularization.LogRegularModels.spanIn L T = Desingularization.LogRegularModels.spanIn L {t} := by
  have hTg : ∀ t ∈ T, t ∈ Desingularization.LogRegularModels.spanIn L {g} := fun t ht => h ▸ (Submodule.subset_span ht :
    t ∈ Submodule.span L T)
  have hdiv : ∀ t ∈ T, t / g ∈ L := fun t ht => by
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 (hTg t ht)
    rwa [mul_div_cancel_right₀ _ hg]
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ T, Desingularization.LogRegularModels.IsUnitIn L (t / g) := by
    by_contra H
    push Not at H
    have key : ∀ x ∈ Desingularization.LogRegularModels.spanIn L T, x / g ∈ Desingularization.LogRegularModels.nonUnits L := by
      intro x hx
      change x ∈ Submodule.span L T at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨hdiv x hx, H x hx⟩
      | zero => rw [zero_div]; exact zero_mem_nonU L
      | add x y _ _ a b => rw [add_div]; exact add_mem_nonU hL a b
      | smul r x _ a =>
        rw [show r • x = (r : K) * x from rfl, mul_div_assoc]
        exact mul_mem_nonU hL r.2 a
    have hg1 : g ∈ Desingularization.LogRegularModels.spanIn L T := h ▸ (Submodule.subset_span rfl : g ∈ Submodule.span L {g})
    have hk := key g hg1
    rw [div_self hg] at hk
    exact hk.2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one L)
  have ht0 : t ≠ 0 := fun e => hu.2.1 (by rw [e, zero_div])
  refine ⟨t, ht, ht0, ?_⟩
  rw [h]
  ext x
  rw [mem_spanIn_singleton, mem_spanIn_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g)⁻¹, mul_mem hc hu.2.2, ?_⟩
    field_simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g), mul_mem hc hu.1, ?_⟩
    field_simp

theorem adjoin_div_le {R R' : Subalgebra k K} (h : R ≤ R') {J : Set K} {j : K} (hj : j ≠ 0)
    (hJ : J ⊆ Desingularization.LogRegularModels.spanIn R' {j}) : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J) ≤ R' := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact h hx
  · obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 (hJ hf)
    show c * j / j ∈ R'
    rwa [mul_div_cancel_right₀ _ hj]

theorem dominates_of_le_of_mem_spec {R T R0 R' : Subalgebra k K} (hLe : R ≤ T) (h0 : R0 ∈ Desingularization.LogRegularModels.spec T) (h1 : Desingularization.LogRegularModels.Dominates R' R0)
    (h2 : Desingularization.LogRegularModels.Dominates R' R) : Desingularization.LogRegularModels.Dominates R0 R := by
  have hle : R ≤ R0 := hLe.trans (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec h0)
  exact ⟨hle, fun r hr => ⟨hle hr.1, fun hu => (h2.2 hr).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono h1.1 hu)⟩⟩

end Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational
