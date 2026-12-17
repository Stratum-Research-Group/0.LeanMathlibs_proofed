import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.RegularInvariantOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_le {R₀ S : Subalgebra k K} (h : R₀ ≤ S) {X : Set K} : spanIn R₀ X ⊆ spanIn S X := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : S) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_subset_of_le_of_subset_spanIn {R₀ S : Subalgebra k K} (h : R₀ ≤ S) {X T : Set K} (hX : X ⊆ spanIn S T) :
    spanIn R₀ X ⊆ spanIn S T :=
  (spanIn_subset_spanIn_of_le h).trans (spanIn_subset_of_subset_spanIn hX)

theorem spanIn_spanIn_mul_union_eq {R₀ S : Subalgebra k K} (h : R₀ ≤ S) (c : K) (Q P : Set K) :
    spanIn S (spanIn R₀ (spanIn R₀ {f | ∃ x ∈ spanIn R₀ {c}, ∃ y ∈ Q, f = x * y} ∪ P)) =
      spanIn S ({f | ∃ y ∈ spanIn S Q, f = c * y} ∪ spanIn S P) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    apply spanIn_subset_of_le_of_subset_spanIn h
    rintro f (hf | hf)
    · refine spanIn_subset_of_le_of_subset_spanIn h ?_ hf
      rintro g ⟨x, hx, y, hy, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
      have e : x * y = (⟨(r : K), h r.2⟩ : S) • (c * y) := by
        rw [← hr]
        show (r : K) * c * y = (r : K) * (c * y)
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (mem_spanIn_of_mem (Or.inl ⟨y, mem_spanIn_of_mem hy, rfl⟩))
    · exact mem_spanIn_of_mem (Or.inr (mem_spanIn_of_mem hf))
  · apply spanIn_subset_of_subset_spanIn
    rintro f (⟨y, hy, rfl⟩ | hf)
    · induction hy using Submodule.span_induction with
      | mem q hq =>
        apply mem_spanIn_of_mem
        apply mem_spanIn_of_mem (R := R₀)
        apply Or.inl
        apply mem_spanIn_of_mem (R := R₀)
        exact ⟨c, mem_spanIn_of_mem rfl, q, hq, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have e : c * (r • x) = r • (c * x) := by
          show c * ((r : K) * x) = (r : K) * (c * x)
          ring
        rw [e]
        exact Submodule.smul_mem _ _ hx
    · exact spanIn_subset_of_subset_spanIn (fun p hp => mem_spanIn_of_mem (mem_spanIn_of_mem (R := R₀) (Or.inr hp))) hf

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
