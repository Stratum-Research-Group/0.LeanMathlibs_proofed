import Desingularization.SemistableReduction.SeriesFamilies.RestrictionUnitCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictIdealLogSmooth
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.restrictionPreservesUnitCondition (hBase : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k) (hCoeffSpanProperties : CoeffSpanProperties k)
    (hKeep : CoeffPreservationProperties k) (hTor : HasTorusPresentations k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSubm : LogSubmersiveOfIsUnitLogJacobian k) (hSubmTay : LogSubmersiveTaylorSubstitution k) (hIndF : ResidueMapInducedPresentationProperties k)
    (hTay : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) (hSncLogCoordProperties : SncLogCoordProperties k) (hRB : NormalizedClosureProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition k := by
  intro A ξ K' _ _ ρ φ r c hξ hρ hS hφ h1 hcut hU R' hR' R hB
  refine ⟨fun a ha ha0 => RestrictionPreservesUnitCondition.apply_mem_monomials_restrictIdeal hBase hVar hCoherentIdealProperties hCB hRB A.F.var A.F.π φ A.F.idl hφ.1.1.1 hξ hρ hcut
    hR' hB (hφ.2 R hB.1) a ha ha0, ?_⟩
  intro m hm q hq t' q' ht hq' hT
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionPreservesUnitCondition.logSmooth_restrictIdeal_inducedWord_of_isUnit hBase hVar hCoherentIdealProperties hIcl hCoeffSpanProperties hKeep hTor hChF hSubm hSubmTay hIndF hTay hCB hTS hSncLogCoordProperties hRB
    A ξ K' ρ φ r c hξ hρ hS hφ h1 hcut hU R' hR' R hB m hm q hq t' q' ht hq' hT

end Desingularization.SemistableReduction.BallFamilies
