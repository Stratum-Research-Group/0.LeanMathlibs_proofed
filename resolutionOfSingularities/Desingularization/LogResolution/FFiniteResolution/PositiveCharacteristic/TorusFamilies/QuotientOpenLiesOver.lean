import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.QuotientOpenDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem quotientOpenLiesOver (hWP : WallIdealsPrincipal k) (hSO : CubeVariables.ResolutionPredicates.StableUnderIdealOps k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k)
    (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) : QuotientOpenLiesOver k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hs := QuotientOpens.isStable_quotientCenterIdeal hSO hI A N M a b ha hb
  refine ⟨hs, QuotientOpens.isOpenIn_quotientOpen hI hV hN A N M a b ha hb hs, ?_⟩
  intro R' hR'
  obtain ⟨f, g, hf0, hg0, -, -, hu, hpa, hpb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  exact QuotientOpens.exists_quotientOpen_dominated_of_isUnitIn hB hI hV hN hc hM hΞ hs hR'.1 hf0 hg0 hu hpa hpb

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
