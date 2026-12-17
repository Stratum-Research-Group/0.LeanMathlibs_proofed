import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_iff_isUnit {R : Subalgebra k K} {x : K} (hx : x ∈ R) : IsUnitIn R x ↔ IsUnit (⟨x, hx⟩ : R.toSubring) := by
  constructor
  · intro hu
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hu.2.2⟩, Subtype.ext (mul_inv_cancel₀ hu.2.1)⟩
  · intro hU
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hU
    have e : x * (g : K) = 1 := congrArg Subtype.val hg
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at e
    exact ⟨hx, hx0, (eq_inv_of_mul_eq_one_right e) ▸ g.2⟩

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} (h : IsLocalSubalgebra R) : IsLocalRing R.toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨x, hx⟩ := a
  rcases h x hx with h1 | h1
  · exact Or.inl ((isUnitIn_iff_isUnit hx).1 h1)
  · exact Or.inr ((isUnitIn_iff_isUnit (sub_mem (one_mem _) hx)).1 h1)

theorem exists_generator_mem_of_spanIn_eq_singleton {R : Subalgebra k K} (h : IsLocalSubalgebra R) {S : Set K} {g : K} (hg : g ≠ 0)
    (e : spanIn R S = spanIn R {g}) : ∃ t ∈ S, t ≠ 0 ∧ spanIn R {t} = spanIn R {g} := by
  have _ := isLocalRing_of_isLocalSubalgebra h
  have hS : ∀ t ∈ S, t / g ∈ R := fun t ht => by
    have : t ∈ spanIn R {g} := e ▸ subset_spanIn ht
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton_iff.1 this
    rwa [mul_div_cancel_right₀ _ hg]
  obtain ⟨t, ht, hu⟩ : ∃ t ∈ S, IsUnitIn R (t / g) := by
    by_contra H
    push Not at H
    have key : ∀ x ∈ spanIn R S, ∃ hx : x / g ∈ R, ¬ IsUnit (⟨x / g, hx⟩ : R.toSubring) := by
      intro x hx
      change x ∈ Submodule.span R S at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ⟨hS x hx, fun hu => H x hx ((isUnitIn_iff_isUnit _).2 hu)⟩
      | zero =>
        refine ⟨by rw [zero_div]; exact zero_mem _, fun hu => ?_⟩
        have := ((isUnitIn_iff_isUnit _).2 hu).2.1
        exact this (zero_div g)
      | add x y _ _ a b =>
        obtain ⟨ha, ha'⟩ := a
        obtain ⟨hb, hb'⟩ := b
        have hab : (x + y) / g ∈ R := by
          rw [add_div]
          exact add_mem ha hb
        refine ⟨hab, fun hu => ?_⟩
        have e3 : (⟨(x + y) / g, hab⟩ : R.toSubring) = ⟨x / g, ha⟩ + ⟨y / g, hb⟩ :=
          Subtype.ext (add_div x y g)
        rw [e3] at hu
        exact IsLocalRing.nonunits_add ha' hb' hu
      | smul r x _ a =>
        obtain ⟨ha, ha'⟩ := a
        have hm : (r • x) / g ∈ R := by
          change ((r : K) * x) / g ∈ R
          rw [mul_div_assoc]
          exact mul_mem r.2 ha
        refine ⟨hm, fun hu => ha' ?_⟩
        have e2 : (⟨(r • x) / g, hm⟩ : R.toSubring) = ⟨(r : K), r.2⟩ * ⟨x / g, ha⟩ := by
          apply Subtype.ext
          change ((r : K) * x) / g = (r : K) * (x / g)
          rw [mul_div_assoc]
        rw [e2] at hu
        exact isUnit_of_mul_isUnit_right hu
    have hgS : g ∈ spanIn R S := e ▸ subset_spanIn rfl
    obtain ⟨h1, h1'⟩ := key g hgS
    apply h1'
    have : (⟨g / g, h1⟩ : R.toSubring) = 1 := Subtype.ext (div_self hg)
    rw [this]
    exact isUnit_one
  have ht0 : t ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
  refine ⟨t, ht, ht0, Set.Subset.antisymm (spanIn_subset_of_subset_spanIn ?_) (spanIn_subset_of_subset_spanIn ?_)⟩
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact mem_spanIn_singleton_iff.2 ⟨t / g, hu.1, by rw [div_mul_cancel₀ _ hg]⟩
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    refine mem_spanIn_singleton_iff.2 ⟨(t / g)⁻¹, hu.2.2, ?_⟩
    rw [inv_div, div_mul_cancel₀ _ ht0]

theorem isUnitIn_div_of_spanIn_singleton_eq {R : Subalgebra k K} {t g : K} (ht : t ≠ 0) (hg : g ≠ 0)
    (e : spanIn R {t} = spanIn R {g}) : IsUnitIn R (g / t) := by
  obtain ⟨c, hc, hgc⟩ := mem_spanIn_singleton_iff.1 (e ▸ subset_spanIn rfl : g ∈ spanIn R {t})
  obtain ⟨c', hc', htc⟩ := mem_spanIn_singleton_iff.1 (e.symm ▸ subset_spanIn rfl : t ∈ spanIn R {g})
  refine ⟨?_, div_ne_zero hg ht, ?_⟩
  · rw [hgc, mul_div_cancel_right₀ _ ht]
    exact hc
  · rw [inv_div, htc, mul_div_cancel_right₀ _ hg]
    exact hc'

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
