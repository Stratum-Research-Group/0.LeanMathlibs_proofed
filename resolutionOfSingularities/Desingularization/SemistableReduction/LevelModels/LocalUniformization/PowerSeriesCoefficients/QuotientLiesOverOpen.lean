import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WallQuotientOpenDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem quotientOfWallLiesOverOpen (hWP : PullbackPrincipalOnWall vk) (hSO : ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations vk) (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk)
    (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) : QuotientOfWallLiesOverOpen vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ
  have hs := WallQuotients.isStableIdeal_wallQuotientIdeal hSO hI A N M a b ha hb
  refine ⟨hs, WallQuotients.isOpenSubspace_wallQuotientOpen hI hV hN A N M a b ha hb hs, ?_⟩
  intro R' hR'
  obtain ⟨f, g, hf0, hg0, -, -, hu, hpa, hpb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  exact WallQuotients.exists_mem_wallQuotientOpen_dominated_by_comap hB hI hV hN hc hM hΞ hs hR'.1 hf0 hg0 hu hpa hpb

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
