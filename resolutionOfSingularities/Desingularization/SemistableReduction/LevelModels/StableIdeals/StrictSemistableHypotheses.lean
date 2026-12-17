import Desingularization.SemistableReduction.LevelModels.StableIdeals.LevelModel
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings
universe u

def HasStableIdealNearGoodCenters {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk) : Prop :=
  ∃ s, A.IsStableIdeal s ∧ ∀ z ∈ A.F.normalizedTube, (∃ R ∈ A.variety, z.HasCenter R ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates A.F.π R) →
    A.EquivalentAt s A.unitIdeal z ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt s A.unitIdeal) z

def StrictSemistableOfStableGoodIdeal {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : Prop :=
  (∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame vk, Desingularization.SemistableReduction.LevelSubrings.HasStableIdealNearGoodCenters A) → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames vk

end Desingularization.SemistableReduction.LevelSubrings
