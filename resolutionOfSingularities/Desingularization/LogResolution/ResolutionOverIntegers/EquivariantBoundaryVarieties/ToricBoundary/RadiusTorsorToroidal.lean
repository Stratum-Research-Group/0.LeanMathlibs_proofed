import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryComponentValuation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionNormalizedBlowup Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart
universe u

theorem spanIn_image_subset_of_subset {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
    [IsScalarTower k K K'] {R : Subalgebra k K} {R' : Subalgebra k K'} (hRR' : ∀ x ∈ R, algebraMap K K' x ∈ R')
    {S S' : Set K} (h : spanIn R S ⊆ spanIn R S') :
    spanIn R' (algebraMap K K' '' S) ⊆ spanIn R' (algebraMap K K' '' S') := by
  unfold spanIn
  intro x hx
  rw [SetLike.mem_coe] at hx ⊢
  refine (Submodule.span_le.2 ?_) hx
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ Submodule.span R S' := h (Submodule.subset_span hs)
  clear hs
  rw [SetLike.mem_coe]
  induction hs' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    show algebraMap K K' ((c : K) * a) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨_, hRR' c c.2⟩ : R') ha

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
