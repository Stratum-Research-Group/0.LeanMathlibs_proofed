import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IdealNormContinuity
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackAlongCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PointOverResidueOfNormalImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem componentRestrictionSnc_of_pullbackAlongIsCoherentCosupported (hN : ResidueImageIntegrallyClosedOffBoundary.{u} p) (hS : ResidueImageNormalOverBoundary.{u} p) (hQ : PullbackAlongIsCoherentCosupported.{u} p) (hT : TraceDivisorsSncOverBoundary.{u} p) :
    ComponentRestrictionSnc.{u} p := by
  intro K _ _ _ F hF m D hD hDS W hW O hOD KH _ _ _ ρ hρ FH hFH V hVW hsnc hprin
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  obtain ⟨hWv, -, -, hπQ, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hO := (hD.1 0).2 O hOD
  have hOv : IsValuationSubalgebra O := hO.2.1.1
  have hOW : O ∈ W := ((hiff O).2 ⟨hO.1, hO.2.2⟩).1
  have hNV : ∀ R ∈ V, R ≤ O → IsNormal (residueSubalgebra O ρ R) := by
    intro R hRV hRO
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · obtain ⟨hRX, h1X⟩ := (hiff R).1 ⟨hVW.1 hRV, h1⟩
      exact hN K F hF D hD O hOD KH ρ hρ R hRX h1X hRO
    · exact hS K F hF D hD W hW O hOD KH ρ hρ R (hVW.1 hRV) hRO h1 (hsnc R hRV h1)
  refine ⟨?_, hT K F hF D hD hDS W hW O hOD KH ρ hρ FH hFH V hVW hsnc hprin, ?_, ?_⟩
  · rw [hFH.1]; exact isOpenSubspace_componentPart hρ hOv hWv hOW hVW hNV
  · rintro S ⟨R, hRV, hRO, rfl⟩
    have hSX : residueSubalgebra O ρ R ∈ FH.X := by
      rw [hFH.1]; exact residueSubalgebra_mem_normalizedClosure hρ hWv (hVW.1 hRV) hRO (hNV R hRV hRO)
    unfold IsPrincipalAt
    rw [hI.pull_self FH.var FH.idl hSX, hFH.2.1 _ hSX]
    obtain ⟨g, hg⟩ := hprin R hRV
    have hsub : pullback F.X F.π R ⊆ R := spanIn_subset (by
      rintro f ⟨R0, hR0, hd0, hf⟩
      exact hd0.1 ((hI.at_pt (isOpenSubspace_self F.var) F.idl hR0).1 hf))
    have hgR : g ∈ R := hsub (by rw [hg]; exact Submodule.subset_span rfl)
    exact ⟨_, pullbackAlong_residueSubalgebra_eq_spanIn_singleton hρ hOv hI hWv hπQ.1 (hVW.1 hRV) hRO hg (hRO hgR)⟩
  · intro C hC
    exact isTubeNeighborhood_componentPart hN hQ F hF D hD hDS hW hOD hρ hFH hVW hNV C hC

theorem componentRestrictionSnc_of_residueImageNormalOverBoundary (hN : ResidueImageIntegrallyClosedOffBoundary.{u} p) (hS : ResidueImageNormalOverBoundary.{u} p) (hT : TraceDivisorsSncOverBoundary.{u} p) : ComponentRestrictionSnc.{u} p :=
  componentRestrictionSnc_of_pullbackAlongIsCoherentCosupported p hN hS (pullbackAlongIsCoherentCosupported p) hT

theorem componentRestrictionSnc_of_traceDivisorsSncOverBoundary (hT : TraceDivisorsSncOverBoundary.{u} p) : ComponentRestrictionSnc.{u} p :=
  componentRestrictionSnc_of_residueImageNormalOverBoundary p (residueImageIntegrallyClosedOffBoundary_of_imagePointNormalOffBoundary p (imagePointNormalOffBoundary p)) (residueImageNormalOverBoundary p) hT

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
