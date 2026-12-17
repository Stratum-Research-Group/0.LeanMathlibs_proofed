import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.WallTorification
import Desingularization.SemistableReduction.SeriesFamilies.WallQuotient
import Desingularization.SemistableReduction.SeriesFamilies.MuPowerGrading
import Desingularization.SemistableReduction.SeriesFamilies.MuInvariantChartDescent
import Desingularization.SemistableReduction.SeriesFamilies.InvariantOpenWall
import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableTorusIdeal
import Desingularization.SemistableReduction.SeriesFamilies.PrincipalWallIdeals
import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientOverOpen
import Desingularization.SemistableReduction.SeriesFamilies.TorsorLocalization
import Desingularization.SemistableReduction.SeriesFamilies.WallBlowupOfPullback
import Desingularization.SemistableReduction.SeriesFamilies.DescendedModelOfWall
import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealCosupport
import Desingularization.SemistableReduction.SeriesFamilies.CoherentWeightZeroIdeal
import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealPreservation
import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientBlowupWeightZero
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsWallTorification (hExtUp : ExtendStrictlyStableIdeal k) (hTG : TorificationBlowupPreservesGoodOnWall k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hG : GradingProperties k)
    (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hCF : CubeProperties k) (hChF : PresentationChainWordProperties k) (hStab : StableIdealSheafProperties k) (hK : CoeffPreservationProperties k) (hTor : HasTorusPresentations k)
    (hS : CoeffSpanProperties k) (hIcl : IntegralClosureProperties k) (hCG : ClosureExtensionProperties k) : Desingularization.SemistableReduction.Cubes.ExistsWallTorification k := by
  have hWO := wallIsInvariantOpen k hB hV hG hI hN
  have hTS := torusIdealStrictlyStableOnWall k (existsMuPowerGrading k) (muInvariantChartDescends k hB) hWO (wallIdealsPrincipal k hB)
    hCF hChF hStab hK hTor hB hV hG hI hN hS hIcl
  exact existsWallTorification_of_extendStrictlyStableIdeal k hExtUp hWO hTS hTG hB hV hN hCG

theorem existsWallQuotient (hExtUp : ExtendStrictlyStableIdeal k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hG : GradingProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k)
    (hIc : IntegralClosureProperties k) (hNF : NormalizationFinite k) (hNI : NormalizationInvariant k) (hCG : ClosureExtensionProperties k) (hSO : IsStableUnderIdealOps k) (hChF : PresentationChainWordProperties k)
    (hSt : StableIdealSheafProperties k) (hCF : CubeProperties k) : Desingularization.SemistableReduction.Cubes.ExistsWallQuotient k := by
  have hMu := existsMuPowerGrading k
  have hGL := muInvariantChartDescends k hB
  have hWO := wallIsInvariantOpen k hB hV hG hI hN
  have hWP := wallIdealsPrincipal k hB
  have hQU := wallQuotientLiesOverOpen k hWP hSO hB hV hI hN
  have hTP := wallPointIsTorsorLocalization_of_existsMuPowerGrading k hB hG hMu hWO
  have hWallIsBlowup := wallIsBlowupOfPullback k hWP hTP hCF hB hV hI hN
  have h1 := weightZeroIdealIsCoherent_of_gradingProperties k hB hV hI hN hIc hG hNF hNI hMu hGL hQU
  have h2 := weightZeroIdealKept hB hV hI hN hIc hChF hSt hCF hQU
  have h3 := weightZeroIdealCosupported_of_coherentIdealProperties k hB hV hI
  have h4 := wallQuotientMemBlowupWeightZero_of_theories k hB hI hV hN hG hNF hNI hMu hGL hWP hQU
  have hR := existsDescendedModelOfWall_of_weightZeroIdeal k hV hI hN hCG hQU h1 h2 h3 h4
  exact existsWallQuotient_of_extend_of_wall k hExtUp hWP hQU hR hWallIsBlowup
end Desingularization.SemistableReduction.BallFamilies
