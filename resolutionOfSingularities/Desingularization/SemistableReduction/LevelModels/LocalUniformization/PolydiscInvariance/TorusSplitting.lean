import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusPresentationFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem torusSplitsIntoHomogeneousTori_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : TorusSplitsIntoHomogeneousTori vk := by
  intro K _ _ j G tor hT
  exact WeightLattice.exists_torusPresentation_factorization hWeightedBoundProperties hA hB G tor hT

theorem torusMapsCoeffsIntoOfBasisTori_of_coeffSpanProperties (hA : CoeffSpanProperties vk) (hB : PowerSeriesExtensionProperties vk) : TorusMapsCoeffsIntoOfBasisTori vk := by
  intro K _ _ j r G tor K₀ χ σ _ t x hT hV hK₀ hχ ht
  exact WeightLattice.mapsCoeffsInto_span_expansion_of_basisTorus hA hB G tor K₀ χ t x hT hV hK₀ hχ ht

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
