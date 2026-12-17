import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalMonomializationCharP
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FamilyGaussExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ThickAdjoinTuple
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RepresentationExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TorusFamilyOfVariable
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageDirectionAffineCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PullbackChart
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.ValuationChartsOverFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.EmbeddedResolutionCharP
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer

open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

universe u

theorem valuationChartsOverFFinite_of_stableTranslationChart (hHahnFieldLargeComplete : Desingularization.LogResolution.AdditiveWords.HahnFieldIsLargeComplete.{u}) (hExistsStableTranslationChart : Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u}) (p : ℕ) [Fact p.Prime] :
    Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.ValuationChartsOverFFiniteOfThickUniformization.{u} p :=
  fun hE k _ _ _ n =>
    charP_of_familyExtendsToGaussExtension k p hHahnFieldLargeComplete (@familyExtendsToGaussExtension k _ _) (localMonomializationOverGroundOfCharP_of_fFiniteCharPos k) (@ImageDirections.imageOfDirectionIsDirectionWithAffineCenter k _ _)
      (@ImageDirections.directionExtendsAlongGaussExtension k _ _) (@chartOverGroundLifts k _ _) (@stableChartKeepsFamilyOfThick k _ _)
      (@representationExtends k _ _) (@torusOfVariableIsFamily k _ _) hExistsStableTranslationChart (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.charP_ground_of_thick_fFinite p hE) n

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
