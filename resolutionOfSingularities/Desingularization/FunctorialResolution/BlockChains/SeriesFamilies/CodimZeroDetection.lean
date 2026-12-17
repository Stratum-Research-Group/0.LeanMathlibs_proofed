import Desingularization.SemistableReduction.SeriesFamilies.CodimZeroDetection
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MonomialValuationBound
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.detectsOfCodimZero_of_monomialMemIntegralClosure (hMonomialMemIntegralClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialMemIntegralClosure k) (hEU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hCL : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hLL : LogBlowupLocalProperties k) (hGO : GoodLocusIsOpen k) (hMM : TaylorCoeffIdealMonomial k) (hMS : MonomialIdealBoundsTaylor k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hNormalizedBlowupChart : BirationalAlgebra.NormalizedBlowupChartDescription k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k)
    (hG : GaussNormProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DetectsOfCodimZero k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimensionZero.detectsOfCodimZero_of_monomialValuationLeNorm k (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.monomialValuationLeNorm k hMonomialMemIntegralClosure hEU hCL hStableIdealSheafProperties hLL hGO hB hV hI hNormalizedBlowupChart hM hPt hG)
    hGO hM.pullbackIdealQuasiCoherent hMM hMS

end Desingularization.SemistableReduction.BallFamilies
