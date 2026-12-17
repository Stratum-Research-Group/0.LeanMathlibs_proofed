import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WallQuotientModel
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsWallQuotient (hExtUp : StrictStableIdealExtends k) (hWP : WallIdealsPrincipal k) (hU : QuotientOpenLiesOver k) (hR : QuotientModelDescends k) (hWallIsBlowupOfPullback : WallIsBlowupOfPullback k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsWallQuotient k := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ
  by_cases hE : (wall A B i μ M a b Ξ).Nonempty
  · obtain ⟨hs0, hUo, hUw⟩ := hU A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨R1, hR1⟩ := hE
    obtain ⟨R₀, hR₀, -⟩ := hUw R1 hR1
    obtain ⟨r₀, hSI, hCo, hW⟩ := hR A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨I, d, hI, hIn, -⟩ :=
      hExtUp A (quotientCenterIdeal A N M a b) (quotientOpen A N M a b) r₀ hs0 hUo ⟨R₀, hR₀⟩ hSI hCo
    have hdown : ∀ R' ∈ wall A B i μ M a b Ξ, R'.comap i ∈ normalizedBlowup A.space I := by
      intro R' hR'
      rw [hIn]
      exact hW R' hR'
    refine ⟨I, hI, ?_⟩
    intro R' hR' hOW
    have hw : R' ∈ wall A B i μ M a b Ξ := ⟨hR', hOW⟩
    obtain ⟨f, g, -, -, -, -, -, hfa, hgb⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hw
    exact ⟨hdown R' hw, ⟨f, hfa⟩, ⟨g, hgb⟩,
      hWallIsBlowupOfPullback A B i μ N M a b Ξ hC hM ha hb hΞ I hI hdown R' hw⟩
  · refine ⟨a, ha, ?_⟩
    intro R' hR' hOW
    exact absurd ⟨R', hR', hOW⟩ hE

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
