import Desingularization.SemistableReduction.SeriesFamilies.WallQuotient
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientDefs
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.existsWallQuotient_of_extend_of_wall (hExtUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k) (hWP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k) (hU : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotientLiesOverOpen k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsDescendedModelOfWall k) (hWallIsBlowupOfPullback : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIsBlowupOfPullback k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallQuotient k := by
  intro A B i μ N M a b Ξ hC hM ha hb hΞ
  by_cases hE : (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ).Nonempty
  · obtain ⟨hs0, hUo, hUw⟩ := hU A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨R1, hR1⟩ := hE
    obtain ⟨R₀, hR₀, -⟩ := hUw R1 hR1
    obtain ⟨r₀, hSI, hCo, hW⟩ := hR A B i μ N M a b Ξ hC hM ha hb hΞ
    obtain ⟨I, d, hI, hIn, -⟩ :=
      hExtUp A (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientIdeal A N M a b) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientOpen A N M a b) r₀ hs0 hUo ⟨R₀, hR₀⟩ hSI hCo
    have hdown : ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I := by
      intro R' hR'
      rw [hIn]
      exact hW R' hR'
    refine ⟨I, hI, ?_⟩
    intro R' hR' hOW
    have hw : R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ := ⟨hR', hOW⟩
    obtain ⟨f, g, -, -, -, -, -, hfa, hgb⟩ := hWP A B i μ N M a b Ξ hC hM ha hb hΞ R' hw
    exact ⟨hdown R' hw, ⟨f, hfa⟩, ⟨g, hgb⟩,
      hWallIsBlowupOfPullback A B i μ N M a b Ξ hC hM ha hb hΞ I hI hdown R' hw⟩
  · refine ⟨a, ha, ?_⟩
    intro R' hR' hOW
    exact absurd ⟨R', hR', hOW⟩ hE

end Desingularization.SemistableReduction.BallFamilies
