import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SpecializationOfPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem isSncAt_of_radicalIn_eq {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π π' : IdealSheaf k K} {R : Subalgebra k K}
    (hπ : π R ⊆ R) (h : radicalIn R (π R) = radicalIn R (π' R)) (hs : IsSncAt π R) : IsSncAt π' R := by
  obtain ⟨C, hC⟩ := hs
  refine ⟨{ C with
    mono := fun m hm hm0 h' => C.mono m hm hm0 (fun f hf => ?_)
    bdry := by obtain ⟨a₀, ha₀, h1, h2⟩ := C.bdry; exact ⟨a₀, ha₀, h1, h ▸ h2⟩ }, hC⟩
  have hf' : f ∈ radicalIn R (π' R) :=
    h ▸ (⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩ : f ∈ radicalIn R (π R))
  obtain ⟨-, n, hn⟩ := hf'
  obtain ⟨-, m', hm'⟩ := CubeExtension.spanIn_subset_radicalIn h' hn
  exact ⟨hπ hf, n * m', by rw [pow_mul]; exact hm'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
