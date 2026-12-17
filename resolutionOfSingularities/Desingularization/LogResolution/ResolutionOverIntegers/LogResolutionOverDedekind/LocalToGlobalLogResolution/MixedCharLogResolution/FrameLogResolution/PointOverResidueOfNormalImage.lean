import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PointOverResidueOfIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentRestrictionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AdmissibleIdealPullbackToComponent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem residueImageIntegrallyClosedOffBoundary_of_imagePointNormalOffBoundary (h : ImagePointNormalOffBoundary.{u} p) : ResidueImageIntegrallyClosedOffBoundary.{u} p := by
  intro K _ _ _ F hF m D hD O hO KH _ _ _ ρ hρ R hR h1 hRO x hx
  exact h K F hF D hD O hO KH ρ hρ R hR h1 hRO x hx

theorem residueImageNormalOverBoundary : ResidueImageNormalOverBoundary.{u} p := by
  intro K _ _ _ F hF m D hDD W hW O hO KH _ _ _ ρ hρ R hRW hRO _ hsnc
  obtain ⟨hWv, -, -, hπQ, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  obtain ⟨hOX, hOdvr, hO1⟩ := (hDD.1 0).2 O hO
  have hOW : O ∈ W := ((hiff O).2 ⟨hOX, hO1⟩).1
  obtain ⟨⟨C, hS⟩, -⟩ := hsnc
  obtain ⟨A, hA, hRA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt hWv hRW
  have hOsp : O ∈ spec R := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).gen hWv hRW).2 ⟨hOW, hRO⟩
  have hπR : pullback F.X F.π R ⊆ R :=
    ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p).at_pt (isOpenSubspace_self hWv) hπQ.1 hRW).1
  have hG : {f | ∃ a ∈ pullback F.X F.π R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆ nonUnitsIn O := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mul_comm]
    exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.mul_mem_nonUnitsIn (hb.2 O (Set.mem_iUnion.2 ⟨0, hO⟩) hRO) (hRO (hπR ha))
  have hπ : spanIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) ⊆ nonUnitsIn O :=
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hOdvr.1 (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.spanIn_subset_nonUnitsIn hRO hOdvr.1 hG)
  exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback.isNormal_imagePoint (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) ⟨A, hA, hRA⟩ hRO hOsp hOdvr.1 C hS hπ ρ hρ

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
