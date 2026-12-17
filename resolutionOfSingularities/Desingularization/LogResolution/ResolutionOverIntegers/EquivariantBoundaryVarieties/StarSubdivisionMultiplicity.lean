import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MultiplicityDecrease
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem normalization_eq_self_of_isChartPoint (hB : ChartAxioms k) {R : Subalgebra k K} (hP : IsChartPoint R) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R = R := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact (hB.pt hP).2.1 x hx
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral R x
    have : x = algebraMap R K ⟨x, hx⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap

theorem normalizedBlowupChart_singleton_one (hB : ChartAxioms k) {R : Subalgebra k K} (hP : IsChartPoint R) : normalizedBlowupChart R {1} 1 = R := by
  unfold normalizedBlowupChart
  have : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / 1) '' ({1} : Set K)) = R := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      apply Set.union_subset subset_rfl
      simp [R.one_mem]
    · intro x hx
      exact Algebra.subset_adjoin (Or.inl hx)
  rw [this, normalization_eq_self_of_isChartPoint hB hP]

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by simp [Algebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
