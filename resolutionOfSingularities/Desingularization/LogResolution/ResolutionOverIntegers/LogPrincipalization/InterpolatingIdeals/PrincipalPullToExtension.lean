import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.PullToExtensionComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectivityStability
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem isPrincipalAt_pullToExtension {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : ∀ c ∈ X, IsPrincipalAt J c)
    {R : Subalgebra k K'} (hR : IsLocalSubalgebra R) : IsPrincipalAt (pullToExtension X J) R := by
  by_cases h : ∃ c ∈ X, Dominates (comapBase (K := K) R) c
  · obtain ⟨c, hc, dc⟩ := h
    obtain ⟨g, hg⟩ := hJ c hc
    refine ⟨algebraMap K K' g, Set.Subset.antisymm (spanIn_subset_of_subset_spanIn ?_) (spanIn_subset_of_subset_spanIn ?_)⟩
    · rintro _ ⟨f, ⟨c', hc', dc', hf⟩, rfl⟩
      obtain rfl : c' = c := eq_of_dominates_of_isLocalSubalgebra hX (isLocalSubalgebra_comapBase hR) hc' hc dc' dc
      rw [hg] at hf
      have hmap := algebraMap_mem_spanIn_image_of_le_comapBase dc.1 hf
      rwa [Set.image_singleton] at hmap
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      have hgJ : g ∈ J c := hg ▸ subset_spanIn rfl
      exact subset_spanIn ⟨g, ⟨c, hc, dc, hgJ⟩, rfl⟩
  · push Not at h
    refine ⟨0, Set.Subset.antisymm (spanIn_subset_of_subset_spanIn ?_) (spanIn_subset_of_subset_spanIn ?_)⟩
    · rintro _ ⟨f, ⟨c, hc, dc, -⟩, rfl⟩
      exact absurd dc (h c hc)
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact Submodule.zero_mem _

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem subset_radicalIn_of_isMonomialIdealAt {π J : IdealSheaf k K} {R : Subalgebra k K} (hM : IsMonomialIdealAt π J R) {x : K} (hx : x ∈ J R)
    (hx0 : x ≠ 0) : π R ⊆ radicalIn R (J R) := by
  rw [hM] at hx
  obtain ⟨y, ⟨hyJ, hyM⟩, -⟩ := exists_ne_zero_of_mem_spanIn hx hx0
  intro f hf
  obtain ⟨hfR, n, hn⟩ := hyM.2.2 hf
  refine ⟨hfR, n, ?_⟩
  have hsub : spanIn R {y} ⊆ spanIn R (J R) :=
    spanIn_subset_of_subset_spanIn (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact subset_spanIn hyJ)
  exact hsub hn

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.PullbackComapBase
