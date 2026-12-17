import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StablePreimageOfIntegralClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

theorem stableIdealsRestrict_of_properties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hR : ClosureNormalizationProperties k) (hT : StrictlyStableIdealProperties k) (hB : SubalgebraSpecProperties k)
    (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hTor : TorusPresentationProperties k) (hK : PreservationProperties k) : StableIdealsRestrict k := by
  intro A K' _ _ F' c' ξ ρ φ hres hφ _
  refine ⟨?_, ?_⟩
  · intro σ hσ hφσ
    exact StableIdealsRestrict.isStableIdeal_restrictIdeal hR hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ σ hσ hφσ
  · intro J' hJ'
    exact StableIdealsRestrict.isStable_preimageIdeal_integralClosureIdeal hR hT hB hV hI hIc hTor hK A F' c' ξ ρ φ hres hφ J' hJ'

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
