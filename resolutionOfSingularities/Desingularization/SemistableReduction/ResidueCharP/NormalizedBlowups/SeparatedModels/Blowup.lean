import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.IntegralClosureOfIdeals.NormalizationMonotonicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
universe u
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
def blowup {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] (W : ModelSpace vk K) (J : IdealSheaf vk K) : ModelSpace vk K :=
  {R' | ∃ R ∈ W, ∃ j ∈ J R, j ≠ 0 ∧
    R' ∈ spec (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' J R)) ∧ Dominates R' R}
end Desingularization.SemistableReduction.BlowupModels

namespace Desingularization.SemistableReduction.BlowupModels.DominatingModel
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

namespace NonunitsIn

theorem mem_span_singleton_iff {L : Subalgebra vk.integer K} {x g : K} : x ∈ span L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem add_mem_nonunitsIn {L : Subalgebra vk.integer K} (hL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra L) {x y : K} (hx : x ∈ nonunitsIn L)
    (hy : y ∈ nonunitsIn L) : x + y ∈ nonunitsIn L := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hL]
  change _ ∈ Submodule.span L (nonunitsIn L)
  exact add_mem (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonunitsIn {L : Subalgebra vk.integer K} (hL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra L) {r x : K} (hr : r ∈ L)
    (hx : x ∈ nonunitsIn L) : r * x ∈ nonunitsIn L := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hL]
  change _ ∈ Submodule.span L (nonunitsIn L)
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mul_mem_span hr (Submodule.subset_span hx)

theorem zero_mem_nonunitsIn (L : Subalgebra vk.integer K) : (0 : K) ∈ nonunitsIn L := ⟨zero_mem _, fun h => h.2.1 rfl⟩

end NonunitsIn
open Desingularization.SemistableReduction.BlowupModels.DominatingModel.NonunitsIn

theorem exists_mem_span_eq_span_singleton_of_span_eq {L : Subalgebra vk.integer K} (hL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra L) {T : Set K} (hT : T ⊆ L) {g : K}
    (hg : g ≠ 0) (h : span L T = span L {g}) : ∃ t ∈ T, t ≠ 0 ∧ span L T = span L {t} := by
  have hTg : ∀ t ∈ T, t ∈ span L {g} := fun t ht => h ▸ (Submodule.subset_span ht :
    t ∈ Submodule.span L T)
  have hdiv : ∀ t ∈ T, t / g ∈ L := fun t ht => by
    obtain ⟨c, hc, rfl⟩ := mem_span_singleton_iff.1 (hTg t ht)
    rwa [mul_div_cancel_right₀ _ hg]
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ T, IsUnitIn L (t / g) := by
    by_contra H
    push Not at H
    have key : ∀ x ∈ span L T, x / g ∈ nonunitsIn L := by
      intro x hx
      change x ∈ Submodule.span L T at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨hdiv x hx, H x hx⟩
      | zero => rw [zero_div]; exact zero_mem_nonunitsIn L
      | add x y _ _ a b => rw [add_div]; exact add_mem_nonunitsIn hL a b
      | smul r x _ a =>
        rw [show r • x = (r : K) * x from rfl, mul_div_assoc]; exact mul_mem_nonunitsIn hL r.2 a
    have hg1 : g ∈ span L T := h ▸ (Submodule.subset_span rfl : g ∈ Submodule.span L {g})
    have := key g hg1
    rw [div_self hg] at this
    exact this.2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_one L)
  have ht0 : t ≠ 0 := fun e => hu.2.1 (by rw [e, zero_div])
  refine ⟨t, ht, ht0, ?_⟩
  rw [h]
  ext x
  rw [mem_span_singleton_iff, mem_span_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g)⁻¹, mul_mem hc hu.2.2, ?_⟩
    field_simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g), mul_mem hc hu.1, ?_⟩
    field_simp

theorem adjoin_div_le_of_subset_span_singleton {R R' : Subalgebra vk.integer K} (h : R ≤ R') {J : Set K} {j : K} (hj : j ≠ 0)
    (hJ : J ⊆ span R' {j}) : Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / j) '' J) ≤ R' := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact h hx
  · obtain ⟨c, hc, rfl⟩ := mem_span_singleton_iff.1 (hJ hf)
    show c * j / j ∈ R'
    rwa [mul_div_cancel_right₀ _ hj]

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra vk.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (h1 : R' ∈ spec R)
    (h2 : Dominates R' R) : R' = R :=
  (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1 h2.1).unique
    ⟨h1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R'⟩ ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_self hR, h2⟩

theorem eq_of_mem_spec_of_le_of_dominates {T R' Q : Subalgebra vk.integer K} (hR' : R' ∈ spec T) (hTQ : T ≤ Q) (hd : Dominates R' Q)
    (hQ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra Q) : R' = Q :=
  eq_of_mem_spec_of_dominates hQ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_of_le_of_le hR' hTQ hd.1) hd

theorem subset_span_singleton_of_dominates {Q R' : Subalgebra vk.integer K} (hQ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra Q) (hd : Dominates R' Q) {J : Set K}
    {t j : K} (ht : t ∈ J) (hj : j ∈ J) (hj0 : j ≠ 0) (hJQ : J ⊆ span Q {t})
    (hJR : J ⊆ span R' {j}) : J ⊆ span Q {j} := by
  obtain ⟨w, hw, ejw⟩ := mem_span_singleton_iff.1 (hJQ hj)
  obtain ⟨u, hu, etu⟩ := mem_span_singleton_iff.1 (hJR ht)
  have hwu : w * u = 1 := by
    have e : j = (w * u) * j := by rw [mul_assoc, ← etu, ← ejw]
    exact mul_right_cancel₀ hj0 (e.symm.trans (one_mul j).symm)
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hwu
  have hwinv : w⁻¹ = u := (eq_inv_of_mul_eq_one_right hwu).symm
  have hwU : IsUnitIn Q w := by
    by_contra hn
    have hn' := (hd.2 ⟨hw, hn⟩).2
    exact hn' ⟨hd.1 hw, hw0, hwinv ▸ hu⟩
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_span_singleton_iff.1 (hJQ hf)
  refine mem_span_singleton_iff.2 ⟨c * w⁻¹, mul_mem hc hwU.2.2, ?_⟩
  rw [ejw]
  field_simp

theorem dominates_of_mem_spec_of_dominates {R T R0 R' : Subalgebra vk.integer K} (hLe : R ≤ T) (h0 : R0 ∈ spec T) (h1 : Dominates R' R0)
    (h2 : Dominates R' R) : Dominates R0 R := by
  have hle : R ≤ R0 := hLe.trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec h0)
  exact ⟨hle, fun r hr => ⟨hle hr.1, fun hu => (h2.2 hr).2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono h1.1 hu)⟩⟩

end Desingularization.SemistableReduction.BlowupModels.DominatingModel
