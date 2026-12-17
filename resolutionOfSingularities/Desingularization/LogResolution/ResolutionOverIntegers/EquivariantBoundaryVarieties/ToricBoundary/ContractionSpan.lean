import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupPullback
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_spanIn_one_of_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ spanIn R {(1 : K)} := by
  rw [show x = x * 1 from (mul_one x).symm]
  exact mul_mem_spanIn hx (Submodule.subset_span rfl)

theorem spanIn_contraction_subset {R R' : Subalgebra k K} (hle : R ≤ R') (M N : Set K) :
    spanIn R ({g | g ∈ R ∧ g ∈ spanIn R' M} ∩ N) ⊆ {g | g ∈ R ∧ g ∈ spanIn R' M} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx.1
  | zero => exact ⟨R.zero_mem, Submodule.zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨R.add_mem hx.1 hy.1, add_mem_spanIn hx.2 hy.2⟩
  | smul a x _ hx =>
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    show (a : K) * x ∈ spanIn R' M
    exact mul_mem_spanIn (hle a.2) hx.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
