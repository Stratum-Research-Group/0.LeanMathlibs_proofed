import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.NonUnitCenterCodimension
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballAppendCodimBound_of_modelProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k)
    (hrtc : CodimLEOfRankCodim k) (hch : ChainProperties k) (htor : TorusPresentationProperties k) (hA : PowerSeriesMapProperties k) (hadd : RatiosAlgIndependentAppendRatio k) (hAtY : BallRankConditions.RankConditionAtBallPoint k)
    (hToZ : BallRankConditions.RankConditionTransport k) (hBS : BallRankConditions.BallPresentationCoeffSmall k) (hNP : BallRankConditions.AdjoinedPairTranscendental k) : BallAppending.BallAppendCodimBound k :=
  CongruenceModNonUnits.ballAppendCodimBound_of_codAtOfNotIsUnitCenter hb hM hlf hCodimZeroOfUnitRadius hrtc
    (CongruenceModNonUnits.codAtOfNotIsUnitCenter_of_modelProperties hb hM hch htor hA hadd hAtY hToZ hBS hNP)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
