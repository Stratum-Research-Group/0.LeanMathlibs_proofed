import Desingularization.SemistableReduction.SeriesFamilies.WallDescent
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CoherentWeightZeroIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.DescendedModelOfWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.InvariantOpenWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuPowerGrading
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PrincipalWallIdeals
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StrictlyStableTorusIdeal
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorsorLocalization
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallBlowupOfPullback
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotient
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientBlowupWeightZero
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientOverOpen
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallTorification
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealCosupport
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealPreservation
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallTorification (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hTG : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificationBlowupPreservesGoodOnWall k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hG : GradingProperties k)
    (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hK : CoeffPreservationProperties k) (hTor : HasTorusPresentations k)
    (hS : CoeffSpanProperties k) (hIcl : IntegralClosureProperties k) (hCG : ClosureExtensionProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallTorification k := by
  have hWO := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIsInvariantOpen k hB hV hG hI hN
  have hTS := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.torusIdealStrictlyStableOnWall k (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsMuPowerGrading k) (muInvariantChartDescends k hB) hWO (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIdealsPrincipal k hB)
    hCF hChF hStab hK hTor hB hV hG hI hN hS hIcl
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallTorification_of_extendStrictlyStableIdeal k hExtUp hWO hTS hTG hB hV hN hCG

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallQuotient (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hIc : IntegralClosureProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hCG : ClosureExtensionProperties k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallQuotient k := by
  have hMu := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsMuPowerGrading k
  have hGL := muInvariantChartDescends k hB
  have hWO := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIsInvariantOpen k hB hV hG hI hN
  have hWP := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIdealsPrincipal k hB
  have hQU := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientLiesOverOpen k hWP hSO hB hV hI hN
  have hTP := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallPointIsTorsorLocalization_of_existsMuPowerGrading k hB hG hMu hWO
  have hWallIsBlowup := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallIsBlowupOfPullback k hWP hTP hCF hB hV hI hN
  have h1 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.weightZeroIdealIsCoherent_of_gradingProperties k hB hV hI hN hIc hG hNF hNI hMu hGL hQU
  have h2 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.weightZeroIdealKept hB hV hI hN hIc hChF hSt hCF hQU
  have h3 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.weightZeroIdealCosupported_of_coherentIdealProperties k hB hV hI
  have h4 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientMemBlowupWeightZero_of_theories k hB hI hV hN hG hNF hNI hMu hGL hWP hQU
  have hR := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsDescendedModelOfWall_of_weightZeroIdeal k hV hI hN hCG hQU h1 h2 h3 h4
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallQuotient_of_extend_of_wall k hExtUp hWP hQU hR hWallIsBlowup
end Desingularization.SemistableReduction.BallFamilies
