import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentationFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem torusSplitsByWeights_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : TorusSplitsByWeights vk := by
  intro K _ _ j G tor hT
  obtain ⟨r, χ, t, hV, -, h1, h2⟩ := WeightLattice.exists_torusPresentation_factorization hWeightedBoundProperties hA hB G tor hT
  exact ⟨r, χ, t, hV, h1, h2⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
