import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid

universe u

theorem mem_span_of_le {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : A ≤ R) (S : Set K)
    {x : K} (hx : x ∈ (Submodule.span A S : Set K)) : x ∈ (Submodule.span R S : Set K) := by
  rw [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ (⟨c, h c.2⟩ : R) ha

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
