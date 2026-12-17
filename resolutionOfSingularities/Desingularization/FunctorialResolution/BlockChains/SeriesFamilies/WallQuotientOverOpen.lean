import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientOverOpen
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WallQuotientOpenDomination
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wallQuotientLiesOverOpen (hWP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallIdealsPrincipal k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k)
    (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotientLiesOverOpen k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hs := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isStable_wallQuotientIdeal hSO hI A N M a b ha hb
  refine ⟨hs, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.isOpenIn_wallQuotientOpen hI hV hN A N M a b ha hb hs, ?_⟩
  intro R' hR'
  obtain ⟨f, g, hf0, hg0, -, -, hu, hpa, hpb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallQuotient.exists_mem_wallQuotientOpen_dominated hB hI hV hN hc hM hΞ hs hR'.1 hf0 hg0 hu hpa hpb

end Desingularization.SemistableReduction.BallFamilies
