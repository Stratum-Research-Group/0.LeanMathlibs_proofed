import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrimeDivisorTraceCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRSubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProductSpanOverNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupChartRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ShrunkChartStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealExtensionByClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueUnits

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
variable {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem isUnitIn_of_residue_isUnitIn (hres : IsResidueMap O ρ) {ξ : Subalgebra k KH} {R : Subalgebra k K}
    (hd : Dominates (compositeValuationRing O ρ ξ) R) {y : O} (hyR : (y : K) ∈ R) (hu : IsUnitIn ξ (ρ y)) : IsUnitIn R (y : K) := by
  have hO : IsUnitIn O (y : K) := isUnitIn_of_residueMap_ne_zero hres hu.2.1
  have hV : IsUnitIn (compositeValuationRing O ρ ξ) (y : K) := by
    refine ⟨⟨y.2, hu.1⟩, hO.2.1, hO.2.2, ?_⟩
    rw [residueMap_inv hO]
    exact hu.2.2
  by_contra hn
  exact (hd.2 ⟨hyR, hn⟩).2 hV

theorem residue_isUnitIn_of_isUnitIn (hres : IsResidueMap O ρ) {ξ : Subalgebra k KH} {R : Subalgebra k K}
    (hd : Dominates (compositeValuationRing O ρ ξ) R) {y : O} (hu : IsUnitIn R (y : K)) : IsUnitIn ξ (ρ y) := by
  have hinv := hd.1 hu.2.2
  have hO : IsUnitIn O (y : K) := ⟨y.2, hu.2.1, hinv.1⟩
  refine ⟨(hd.1 hu.1).2, residueMap_ne_zero_of_isUnitIn hres hO, ?_⟩
  rw [← residueMap_inv hO]
  exact hinv.2

theorem inv_mem_residueSubalgebra_of_isUnitIn (hres : IsResidueMap O ρ) {ξ : Subalgebra k KH} {R : Subalgebra k K}
    (hd : Dominates (compositeValuationRing O ρ ξ) R) {z : KH} (hz : z ∈ residueSubalgebra O ρ R) (hu : IsUnitIn ξ z) : z⁻¹ ∈ residueSubalgebra O ρ R := by
  obtain ⟨y, hyR, rfl⟩ := mem_residueSubalgebra_iff.1 hz
  have hR := isUnitIn_of_residue_isUnitIn hres hd hyR hu
  have hO : IsUnitIn O (y : K) := isUnitIn_of_residueMap_ne_zero hres hu.2.1
  rw [← residueMap_inv hO]
  exact residueMap_mem_residueSubalgebra _ hR.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueUnits
