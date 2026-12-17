import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartToricDivisorChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartToric Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem starSubdivisionDictionaryOverZ_powerSeriesBaseRing (hL : ChartToricBoundaryLocalProperties.{u} p) : StarSubdivisionDictionaryOverZ.{u} p := by
  intro K _ _ _ F nD D V hGS η hηV h1η hηS w hw hint hcard
  have hS := starSubdivisionSetting_divisorChartStructureAt p hL F D V hGS η hηV h1η
  obtain ⟨N₀, hN₀, hP⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartToric.exists_starIdeal_isStarSubdivisionChartOver (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructureAt p ⟨K, F, nD, D⟩)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p) (ordIsMonoidValuation_powerSeriesBaseRing p hL) (existsLogCoordOfLogChart_divisorChartStructureAt p _)
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder.monomialEqUnitMulLogCoordMonomial (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (logChartComponentsAreFacets_divisorChartStructureAt p _) (logChartFaceIsUnitFace_divisorChartStructureAt p _) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p)
    (Desingularization.LogResolution.BirationalAlgebra.ToricFans.starSubdivisionNormalFan_of_farkasLemma Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) V η hS
    (blowupChartIsToricLogChart_divisorChartStructureAt p F D V hGS η hηV h1η hS) hηV hηS w hw hint hcard
  refine ⟨N₀, hN₀, fun N hN hd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP N hN hd
  exact ⟨h1, h2, starIdealIsCosupportedInBoundary_powerSeriesBaseRing p hL K F D V hGS η hηV h1η hηS w hw N, h3⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
