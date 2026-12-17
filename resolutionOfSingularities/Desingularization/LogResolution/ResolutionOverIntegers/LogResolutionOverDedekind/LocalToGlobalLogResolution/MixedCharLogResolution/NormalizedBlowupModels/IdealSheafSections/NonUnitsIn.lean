import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.BlowupDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

namespace NonUnitsIn

theorem mem_spanIn_singleton_iff {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem add_mem_nonUnitsIn {L : Subalgebra k K} (hL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra L) {x y : K} (hx : x ∈ nonUnitsIn L)
    (hy : y ∈ nonUnitsIn L) : x + y ∈ nonUnitsIn L := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.spanIn_nonUnitsIn_eq hL]
  change _ ∈ Submodule.span L (nonUnitsIn L)
  exact add_mem (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonUnitsIn {L : Subalgebra k K} (hL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra L) {r x : K} (hr : r ∈ L)
    (hx : x ∈ nonUnitsIn L) : r * x ∈ nonUnitsIn L := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.spanIn_nonUnitsIn_eq hL]
  change _ ∈ Submodule.span L (nonUnitsIn L)
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span hr (Submodule.subset_span hx)

theorem zero_mem_nonUnitsIn (L : Subalgebra k K) : (0 : K) ∈ nonUnitsIn L := ⟨zero_mem _, fun h => h.2.1 rfl⟩

end NonUnitsIn
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.BlowupDomination.NonUnitsIn

theorem exists_generator_mem_of_spanIn_eq_singleton {L : Subalgebra k K} (hL : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra L) {T : Set K} (hT : T ⊆ L) {g : K}
    (hg : g ≠ 0) (h : spanIn L T = spanIn L {g}) : ∃ t ∈ T, t ≠ 0 ∧ spanIn L T = spanIn L {t} := by
  have hTg : ∀ t ∈ T, t ∈ spanIn L {g} := fun t ht => h ▸ (Submodule.subset_span ht :
    t ∈ Submodule.span L T)
  have hdiv : ∀ t ∈ T, t / g ∈ L := fun t ht => by
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 (hTg t ht)
    rwa [mul_div_cancel_right₀ _ hg]
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ T, IsUnitIn L (t / g) := by
    by_contra H
    push Not at H
    have key : ∀ x ∈ spanIn L T, x / g ∈ nonUnitsIn L := by
      intro x hx
      change x ∈ Submodule.span L T at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨hdiv x hx, H x hx⟩
      | zero => rw [zero_div]; exact zero_mem_nonUnitsIn L
      | add x y _ _ a b => rw [add_div]; exact add_mem_nonUnitsIn hL a b
      | smul r x _ a =>
        rw [show r • x = (r : K) * x from rfl, mul_div_assoc]; exact mul_mem_nonUnitsIn hL r.2 a
    have hg1 : g ∈ spanIn L T := h ▸ (Submodule.subset_span rfl : g ∈ Submodule.span L {g})
    have := key g hg1
    rw [div_self hg] at this
    exact this.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_one L)
  have ht0 : t ≠ 0 := fun e => hu.2.1 (by rw [e, zero_div])
  refine ⟨t, ht, ht0, ?_⟩
  rw [h]
  ext x
  rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g)⁻¹, mul_mem hc hu.2.2, ?_⟩
    field_simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c * (t / g), mul_mem hc hu.1, ?_⟩
    field_simp

theorem adjoin_div_le {R R' : Subalgebra k K} (h : R ≤ R') {J : Set K} {j : K} (hj : j ≠ 0)
    (hJ : J ⊆ spanIn R' {j}) : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J) ≤ R' := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact h hx
  · obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 (hJ hf)
    show c * j / j ∈ R'
    rwa [mul_div_cancel_right₀ _ hj]

theorem eq_of_mem_spec_of_dominates {R R' : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R) (h1 : R' ∈ spec R)
    (h2 : Dominates R' R) : R' = R :=
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.existsUnique_mem_spec_dominates (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.1 h1).1 h2.1).unique
    ⟨h1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.dominates_refl R'⟩ ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_self hR, h2⟩

theorem eq_of_mem_spec_of_le_of_dominates {T R' Q : Subalgebra k K} (hR' : R' ∈ spec T) (hTQ : T ≤ Q) (hd : Dominates R' Q)
    (hQ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra Q) : R' = Q :=
  eq_of_mem_spec_of_dominates hQ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_of_le_of_le hR' hTQ hd.1) hd

theorem subset_spanIn_singleton_of_dominates {Q R' : Subalgebra k K} (hQ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra Q) (hd : Dominates R' Q) {J : Set K}
    {t j : K} (ht : t ∈ J) (hj : j ∈ J) (hj0 : j ≠ 0) (hJQ : J ⊆ spanIn Q {t})
    (hJR : J ⊆ spanIn R' {j}) : J ⊆ spanIn Q {j} := by
  obtain ⟨w, hw, ejw⟩ := mem_spanIn_singleton_iff.1 (hJQ hj)
  obtain ⟨u, hu, etu⟩ := mem_spanIn_singleton_iff.1 (hJR ht)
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
  obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 (hJQ hf)
  refine mem_spanIn_singleton_iff.2 ⟨c * w⁻¹, mul_mem hc hwU.2.2, ?_⟩
  rw [ejw]; field_simp

theorem dominates_of_mem_spec_of_dominates {R T R0 R' : Subalgebra k K} (hSubalgLe : R ≤ T) (h0 : R0 ∈ spec T) (h1 : Dominates R' R0)
    (h2 : Dominates R' R) : Dominates R0 R := by
  have hle : R ≤ R0 := hSubalgLe.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.le_of_mem_spec h0)
  exact ⟨hle, fun r hr => ⟨hle hr.1, fun hu => (h2.2 hr).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.IsUnitIn.mono h1.1 hu)⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.BlowupDomination
