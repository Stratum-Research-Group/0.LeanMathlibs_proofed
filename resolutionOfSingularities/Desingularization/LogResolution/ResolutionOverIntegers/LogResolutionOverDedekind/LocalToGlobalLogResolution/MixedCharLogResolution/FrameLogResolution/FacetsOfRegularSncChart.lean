import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetZeroLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

theorem not_isUnitIn_of_mem_spanIn_nonUnitsIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {ξ : Subalgebra k K} [IsLocalRing ξ]
    {S : Set K} (hS : S ⊆ nonUnitsIn ξ) {y : K} (hy : y ∈ spanIn ξ S) : ¬ IsUnitIn ξ y := by
  obtain ⟨hyξ, hmem⟩ := mem_span_of_mem_spanIn (fun x hx => (hS hx).1) hy
  have hle : Ideal.span {x : ξ | (x : K) ∈ S} ≤ IsLocalRing.maximalIdeal ξ := by
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit]
    exact (hS hx).2
  intro hu
  have h := hle hmem
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit] at h
  exact h hu

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
