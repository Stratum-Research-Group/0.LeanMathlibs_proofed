import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.BallCodimAtNonunitCenter
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem ballFamilyCodimLE_of_ballProperties (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hlf : Cubes.LocalizationProperties k) (hCodimZeroOfUnitRadius : CodimZeroOfUnitRadius k)
    (hrtc : CodimLEOfCodAt k) (hch : PresentationChainWordProperties k) (htor : HasTorusPresentations k) (hA : CoeffSpanProperties k) (hadd : RankInAppendTranscendental k) (hAtY : BallRankConditions.RankConditionAtBallPoint k)
    (hToZ : BallRankConditions.RankConditionTransportToCube k) (hBS : BallRankConditions.BallPresentationCoeffSmall k) (hNP : BallRankConditions.BallAddsIndependentPair k) : Cubes.BallFamilyCodimLE k :=
  BallCodimension.ballFamilyCodimLE_of_codimLEAtNonunitCenter hb hM hlf hCodimZeroOfUnitRadius hrtc
    (BallCodimension.codimLEAtNonunitCenter_of_ballProperties hb hM hch htor hA hadd hAtY hToZ hBS hNP)

end Desingularization.SemistableReduction.BallFamilies
