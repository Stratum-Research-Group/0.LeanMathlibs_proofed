import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroTorsorDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace TorusQuotientPrincipal
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_singleton {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem add_mem_nonUnitsIn {L : Subalgebra k K} (hL : IsLocalSubalgebra L) {x y : K} (hx : x ∈ nonUnitsIn L)
    (hy : y ∈ nonUnitsIn L) : x + y ∈ nonUnitsIn L := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hL]
  change _ ∈ Submodule.span L (nonUnitsIn L)
  exact add_mem (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonUnitsIn {L : Subalgebra k K} (hL : IsLocalSubalgebra L) {r x : K} (hr : r ∈ L)
    (hx : x ∈ nonUnitsIn L) : r * x ∈ nonUnitsIn L := by
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hL]
  change _ ∈ Submodule.span L (nonUnitsIn L)
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mul_mem_span hr (Submodule.subset_span hx)

theorem zero_mem_nonUnitsIn (L : Subalgebra k K) : (0 : K) ∈ nonUnitsIn L := ⟨zero_mem _, fun h => h.2.1 rfl⟩

theorem exists_mem_spanIn_eq_spanIn_singleton {L : Subalgebra k K} (hL : IsLocalSubalgebra L) {T : Set K} {g : K}
    (hg : g ≠ 0) (h : spanIn L T = spanIn L {g}) : ∃ t ∈ T, t ≠ 0 ∧ spanIn L T = spanIn L {t} := by
  have hTg : ∀ t ∈ T, t ∈ spanIn L {g} := fun t ht => h ▸ (Submodule.subset_span ht :
    t ∈ Submodule.span L T)
  have hdiv : ∀ t ∈ T, t / g ∈ L := fun t ht => by
    obtain ⟨c, hc, rfl⟩ := mem_spanIn_singleton.1 (hTg t ht)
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
    exact this.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_one L)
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
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem mem_comapBase {R' : Subalgebra k K'} {x : K} : x ∈ comapBase (K := K) R' ↔ algebraMap K K' x ∈ R' := Iff.rfl

theorem exists_spanIn_comapBase_eq_spanIn_singleton {R' : Subalgebra k K'} (hL : IsLocalSubalgebra R') (S : Set K)
    (h : ∃ g, spanIn R' (algebraMap K K' '' S) = spanIn R' {g}) :
    ∃ s, spanIn (comapBase (K := K) R') S = spanIn (comapBase (K := K) R') {s} := by
  obtain ⟨g, hg⟩ := h
  by_cases g0 : g = 0
  · subst g0
    refine ⟨0, ?_⟩
    have hS : ∀ s ∈ S, s = 0 := by
      intro s hs
      have h1 : algebraMap K K' s ∈ spanIn R' {0} :=
        hg ▸ (Submodule.subset_span (Set.mem_image_of_mem (algebraMap K K') hs) :
          algebraMap K K' s ∈ Submodule.span R' (algebraMap K K' '' S))
      obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.1 h1
      rw [mul_zero] at hc
      exact (map_eq_zero_iff _ (algebraMap K K').injective).1 hc
    have e1 : Submodule.span (comapBase (K := K) R') S = ⊥ := Submodule.span_eq_bot.2 hS
    have e2 : Submodule.span (comapBase (K := K) R') ({0} : Set K) = ⊥ := by simp
    change (Submodule.span (comapBase (K := K) R') S : Set K) = (Submodule.span (comapBase (K := K) R') ({0} : Set K) : Set K)
    rw [e1, e2]
  · obtain ⟨t, ⟨s, hs, rfl⟩, ht0, ht⟩ := exists_mem_spanIn_eq_spanIn_singleton hL g0 hg
    have hs0 : s ≠ 0 := fun e => ht0 (by rw [e, map_zero])
    refine ⟨s, ?_⟩
    apply Set.Subset.antisymm
    · change (Submodule.span (comapBase (K := K) R') S : Set K) ⊆ (Submodule.span (comapBase (K := K) R') ({s} : Set K) : Set K)
      refine Submodule.span_le.2 ?_
      intro s' hs'
      have h1 : algebraMap K K' s' ∈ spanIn R' {algebraMap K K' s} :=
        ht ▸ (Submodule.subset_span (Set.mem_image_of_mem (algebraMap K K') hs') :
          algebraMap K K' s' ∈ Submodule.span R' (algebraMap K K' '' S))
      obtain ⟨c, hc, e⟩ := mem_spanIn_singleton.1 h1
      have hc' : c = algebraMap K K' (s' / s) := by
        rw [map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hs0)]
      have hm : s' / s ∈ comapBase (K := K) R' := mem_comapBase.2 (hc' ▸ hc)
      exact mem_spanIn_singleton.2 ⟨s' / s, hm, by field_simp⟩
    · change (Submodule.span (comapBase (K := K) R') ({s} : Set K) : Set K) ⊆ (Submodule.span (comapBase (K := K) R') S : Set K)
      exact Submodule.span_mono (Set.singleton_subset_iff.2 hs)

theorem isPrincipalAt_pullback_of_mem_torusQuotient {X' O' : PointSpace k K'} {Jp : IdealSheaf k K'} {V' : PointSpace k K} (hO : O' ⊆ normalizedBlowup X' Jp) (I : IdealSheaf k K)
    (h : ∀ R' ∈ O', IsPrincipalAt (pullToExtension V' I) R') : ∀ R ∈ torusQuotient (K := K) O', IsPrincipalAt (pullback V' I) R := by
  rintro R ⟨R', hR', rfl⟩
  have hL : IsLocalSubalgebra R' := by
    obtain ⟨R0, -, j, -, -, A, -, hA, -⟩ := hO hR'
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hA).1
  exact exists_spanIn_comapBase_eq_spanIn_singleton hL {f | ∃ R0 ∈ V', Dominates (comapBase (K := K) R') R0 ∧ f ∈ I R0} (h R' hR')
end
end TorusQuotientPrincipal
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
