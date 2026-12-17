import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionLogSmooth
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem restrictedResolution_of_properties (hBase : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hIcl : IntegralClosureProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k)
    (hKeep : PreservationProperties k) (hTor : TorusPresentationProperties k) (hChF : ChainProperties k) (hSubm : LogSubmersiveOfLogJacobianUnit k) (hSubmTay : TaylorSubstitutionOfLogSubmersive k) (hIndF : InducedPresentationProperties k)
    (hTay : LogCharts.TaylorMapExistsUniqueAtPoint k) (hCB : TransverseCutProperties k) (hTS : SncOfTraceOnStratum k) (hRegularParameterProperties : RegularParameterProperties k) (hRB : ClosureNormalizationProperties k) :
    RestrictionPreservesUnit k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hS hφ h1 hcut hU R' hR' R hB
  constructor
  · intro a ha ha0
    exact RestrictionPreservesUnit.residueMap_mem_monomials_restrictIdeal hBase hVar hIdealSheafProperties hCB hRB A.F.var A.F.π φ A.F.idl hφ.1.1.1 hξ hρ hcut
      hR' hB (hφ.2 R hB.1) a ha ha0
  · intro m hm q hq t' q' ht hq' hT
    exact RestrictionPreservesUnit.logSmooth_and_rationalAt_restrict_of_isUnit hBase hVar hIdealSheafProperties hIcl hPowerSeriesMapProperties hKeep hTor hChF hSubm hSubmTay hIndF hTay hCB hTS
      hRegularParameterProperties hRB A ξ K' ρ φ r c hξ hρ hS hφ h1 hcut hU R' hR' R hB m hm q hq t' q' ht hq' hT
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
