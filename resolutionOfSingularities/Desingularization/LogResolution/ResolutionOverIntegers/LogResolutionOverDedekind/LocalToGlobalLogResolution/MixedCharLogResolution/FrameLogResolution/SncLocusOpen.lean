import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.RegularSystemOfParametersOpenOfFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenGenerators

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isUnitIn_generator_of_one_mem {A R : Subalgebra k K} {J : IdealSheaf k K} {S : Set K} (hRA : R ∈ spec A) (hg : IsGeneratedOn A J S)
    (h1 : (1 : K) ∈ J R) : ∃ s ∈ S, IsUnitIn R s := by
  have hB := chartAxioms_of_isNoetherianRing k
  by_contra hno
  push Not at hno
  have hloc := hB.spec_iff.1 hRA
  have hAR : A ≤ R := hloc.2.1
  have hSN : S ⊆ nonUnitsIn R := fun s hs => ⟨hAR (hg.1 hs), hno s hs⟩
  rw [hg.2 R hRA] at h1
  have hN : (1 : K) ∈ nonUnitsIn R := by
    rw [← hB.nonU_add hloc.1]
    exact Submodule.span_mono hSN h1
  exact hN.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenGenerators
