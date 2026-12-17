import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.WallQuotientOpenDomination
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem wallQuotientLiesOverOpen (hWP : WallIdealsPrincipal k) (hSO : GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k)
    (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) : WallQuotientLiesOverOpen k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hs := WallQuotient.isStable_wallQuotientIdeal hSO hI A N M a b ha hb
  refine ⟨hs, WallQuotient.isOpenIn_wallQuotientOpen hI hV hN A N M a b ha hb hs, ?_⟩
  intro R' hR'
  obtain ⟨f, g, hf0, hg0, -, -, hu, hpa, hpb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  exact WallQuotient.exists_mem_wallQuotientOpen_dominated hB hI hV hN hc hM hΞ hs hR'.1 hf0 hg0 hu hpa hpb

end Desingularization.SemistableReduction.BallFamilies
