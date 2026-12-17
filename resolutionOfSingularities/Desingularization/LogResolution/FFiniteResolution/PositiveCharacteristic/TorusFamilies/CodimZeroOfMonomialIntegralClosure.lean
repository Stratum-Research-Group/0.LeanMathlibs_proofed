import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialValuationBound
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem of_monomialMemIntegralClosure (hMonomialMemIntegralClosure : MonomialMemIntegralClosure k) (hEU : StrictStableIdealExtends k) (hCL : ChainLiftsToBlowup k) (hStabilityProperties : StabilityProperties k)
    (hLL : LogBlowupPreservesLogRegular k) (hGO : GoodLocusIsOpen k) (hMM : TaylorCoeffIdealMonomial k) (hMS : MonomialIdealSeen k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k)
    (hG : GaussNormProperties k) : DominatesOfCodimZero k :=
  MonomialValuationBound.of_bound k (monomialValuationBound k hMonomialMemIntegralClosure hEU hCL hStabilityProperties hLL hGO hB hV hI hNormalizedBlowupProperties hM hPt hG)
    hGO hM.pullbackIdealQuasiCoherent hMM hMS

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
