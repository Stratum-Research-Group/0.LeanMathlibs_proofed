import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialPrincipalIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (f : K) : f ∈ spanIn R {f} :=
  Submodule.subset_span rfl

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem mem_of_mem_spanIn {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) {f : K} (hf : f ∈ spanIn R S) :
    f ∈ R := by
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx

def spanSingletonIdeal (R : Subalgebra k K) (m : K) : Ideal R := (Submodule.span R {m}).comap (Algebra.linearMap R K)

theorem mem_ideal_iff_mem_spanIn {R : Subalgebra k K} {m : K} (x : R) : x ∈ spanSingletonIdeal R m ↔ (x : K) ∈ spanIn R {m} := Iff.rfl

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ radicalIn R {m} ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (spanSingletonIdeal R m).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_ideal_iff_mem_spanIn]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_ideal_iff_mem_spanIn] at hn; simpa using hn⟩

theorem spanIn_radicalIn_singleton_subset (R : Subalgebra k K) (m : K) : spanIn R (radicalIn R {m}) ⊆ radicalIn R {m} := by
  intro f hf
  change f ∈ Submodule.span R (radicalIn R {m}) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact mem_radicalIn_singleton_iff.2 ⟨R.zero_mem, by
      have : ((⟨0, R.zero_mem⟩ : R)) = 0 := rfl
      rw [this]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_singleton_iff.1 hx
      obtain ⟨hy', hy''⟩ := mem_radicalIn_singleton_iff.1 hy
      exact mem_radicalIn_singleton_iff.2 ⟨R.add_mem hx' hy', by
        have : (⟨x + y, R.add_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this]; exact Ideal.add_mem _ hx'' hy''⟩
  | smul a x _ hx =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_singleton_iff.1 hx
      have hm : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx'
      exact mem_radicalIn_singleton_iff.2 ⟨hm, by
        have : (⟨a • x, hm⟩ : R) = a * ⟨x, hx'⟩ := by ext; simp [Subalgebra.smul_def]
        rw [this]; exact Ideal.mul_mem_left _ _ hx''⟩

end MonomialPrincipalIdeals
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
