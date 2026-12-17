import Desingularization.SemistableReduction.SeriesFamilies.BallFamilyCodimBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallCodimAtNonunitCenter
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ballFamilyCodimLE_of_ballProperties (hb : BirationalAlgebra.SubalgebraSpectrumProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hlf : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) (hCodimZeroOfUnitRadius : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimZeroOfUnitRadius k)
    (hrtc : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfCodAt k) (hch : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (htor : HasTorusPresentations k) (hA : CoeffSpanProperties k) (hadd : RankInAppendTranscendental k) (hAtY : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.RankConditionAtBallPoint k)
    (hToZ : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.RankConditionTransportToCube k) (hBS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallPresentationCoeffSmall k) (hNP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.BallAddsIndependentPair k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.ballFamilyCodimLE_of_codimLEAtNonunitCenter hb hM hlf hCodimZeroOfUnitRadius hrtc
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallCodimension.codimLEAtNonunitCenter_of_ballProperties hb hM hch htor hA hadd hAtY hToZ hBS hNP)

end Desingularization.SemistableReduction.BallFamilies
