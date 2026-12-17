import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedBlowupChartRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem radicalBoundaryOnBlowupChart : RadicalBoundaryOnBlowupChart.{u} p := by
  intro K _ _ _ F nD D V hGS η hηV h1η J hJ hJoff A r c d e Q y W a₀ hch hAV Γ hGen _ _ j hj R₁ hR₁
  exact RadicalBoundaryBlowupChart.radicalIn_boundaryIdealWithDivisors_normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) F.var hGS.2.2.1 hGS.2.2.2.1
    (MonomialLatticeIndex.isCoherentIdeal_pullback_boundaryIdeal hGS) hηV h1η hJ hJoff hch.1 hAV
    (hch.2.2.2.2.2.1 a₀ hch.2.2.2.2.2.2.1) hch.2.2.2.2.2.2.2.2 e hGen hj hR₁

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
