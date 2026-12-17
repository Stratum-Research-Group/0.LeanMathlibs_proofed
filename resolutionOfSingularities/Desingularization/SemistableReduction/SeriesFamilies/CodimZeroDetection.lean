import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.MonomialValuationBound
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem detectsOfCodimZero_of_monomialMemIntegralClosure (hMonomialMemIntegralClosure : MonomialMemIntegralClosure k) (hEU : ExtendStrictlyStableIdeal k) (hCL : ChainLiftsToBlowupOpen k) (hStableIdealSheafProperties : StableIdealSheafProperties k)
    (hLL : LogBlowupLocalProperties k) (hGO : GoodLocusIsOpen k) (hMM : TaylorCoeffIdealMonomial k) (hMS : MonomialIdealBoundsTaylor k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k)
    (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hNormalizedBlowupChart : BirationalAlgebra.NormalizedBlowupChartDescription k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k)
    (hG : GaussNormProperties k) : DetectsOfCodimZero k :=
  CodimensionZero.detectsOfCodimZero_of_monomialValuationLeNorm k (monomialValuationLeNorm k hMonomialMemIntegralClosure hEU hCL hStableIdealSheafProperties hLL hGO hB hV hI hNormalizedBlowupChart hM hPt hG)
    hGO hM.pullbackIdealQuasiCoherent hMM hMS

end Desingularization.SemistableReduction.BallFamilies
