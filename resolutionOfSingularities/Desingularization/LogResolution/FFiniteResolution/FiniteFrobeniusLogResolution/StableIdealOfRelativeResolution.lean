import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.CodimZeroStratumResolution
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.InsertedStratum
import Desingularization.LogResolution.FFiniteResolution.FiniteFrobeniusLogResolution.SncAboveRankInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

universe u

theorem existsStableIdealSncAboveRank_of_hasRelativeResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAll : ∀ B : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame k, B.HasRelativeResolution) :
    ExistsStableIdealSncAboveRank k := by
  have hL : StratumResolutionOfCodimZero k :=
    stratumResolutionOfCodimZero_of_hasRelativeResolution
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.integralClosureProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupUniversalProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsRestrictionToClosure k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.restrictionIsResolvableOfCoherent k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableIdealsRestrict k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncModelOfResolvable k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.restrictionLogRegularNearNbhd k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncOnFiniteChartCover k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strictlyStableIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.transverseCutProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.monomialIdealProperties k _ _)
      hAll
  have hS : ExistsStableIdealSncAlongInsertedStratum k :=
    existsStableIdealSncAlongInsertedStratum
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupUniversalProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.integralClosureProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.gradedSubalgebraProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strictlyStableIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsLocalization k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationPreservesProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelIsBlowupOfFrame k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.extendFromInvariantOpenIsStable k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.monomialIdealProperties k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.logResolutionOfLogRegularLocus k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.sncWhereRadiusIsUnitPreserved k _ _)
      (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stratumClosureProperties k _ _)
      hL
  exact existsStableIdealSncAboveRank_of_insertedStratum hS
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.strataFiniteness k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.localizationPreservesProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.modelIsBlowupOfFrame k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.stableUnderIdealOps k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.existsLocalization k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.subalgebraSpecProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.idealSheafProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.normalizedBlowupProperties k _ _)
    (@Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.varietyProperties k _ _)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
