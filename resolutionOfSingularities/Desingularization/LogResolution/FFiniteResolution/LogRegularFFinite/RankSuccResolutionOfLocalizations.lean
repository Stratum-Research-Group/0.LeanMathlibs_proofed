import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.RankSuccResolutionOfTorusCoordinate
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBounds.AppendCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem resolutionOfRankSuccResolution_of_relativeEquivalenceOfLocalizations (hAl : ExistsNullCubeLocalizationWithTube k) (hNF : NullFamilyOfCover k) (hJJ : PowUniformizerLeJacobianIdeal k) (hRL : RelativeEquivalenceOfLocalizations k) (hNS : UnitIdealDominatesOnNullFrame k)
    (hNB : NearOnWallExtendsToBand k) (hNE : StableIdealExtendsToCube k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ResolutionOfRankSuccResolution k :=
  resolutionOfRankSuccResolution_of_principalSliceForAll k (generalProperties k) (familyProperties k) (orderCalculus k) (principalSliceForAll k) (cubeProperties k)
    (localizationProperties k) (gaussBoundRules k) (powerSeriesMapProperties k) (powerSeriesHomExtensionLaws k) (gaussPointExistsUnique k) (idealSheafProperties k) (normalizedBlowupUniversalProperties k)
    (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.CodimensionBound.appendStableMemberPreservesCodimLE (k := k) (modelProperties k) (varietyProperties k) (normalizedBlowupProperties k) (chainProperties k)
      (powerSeriesMapProperties k) (rankCodimOfCodimLE k) (codimLEOfRankCodim k))
    (spaceIsNormalizedBlowup k) (varietyProperties k) (strictlyStableIdealProperties k) hAl hNF hJJ hRL hNS hNB hNE

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
