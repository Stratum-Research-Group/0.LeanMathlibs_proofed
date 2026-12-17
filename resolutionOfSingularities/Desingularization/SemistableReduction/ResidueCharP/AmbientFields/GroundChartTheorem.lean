import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientFieldStatements
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.LocalUniformizationReduction
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.EquivFamily
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.BoundedNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrictSemistableHypotheses
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem existsChartStableWithDistinguishedCoordinate_of_chartTheorem {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hT : ChartTheorem k Ω) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate vk Ω := by
  intro _ K₀ j T hE hAI hMonomialLocalUniformization hFull N a hN ha n FF hgrp htor m Ax γ hγ A hA Ψ hΨ
  obtain ⟨s, u, c, ℓ, C, FF', Tor, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hT K₀ j T hE hAI hMonomialLocalUniformization hFull N a hN ha n (fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.ofEquivFamily (FF t)) hgrp htor m Ax γ hγ A hA Ψ hΨ
  exact ⟨s, u, c, ℓ, C, fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.toEquivFamily (FF' t), fun i => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.toEquivFamily (Tor i), h1, h2, h3, h4, h5, h6, h7, h8⟩

def HasChartsAfterGaussExtensionOfHypotheses {k : Type u} [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : Prop :=
  Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties vk → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties vk → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates vk → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords vk → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily vk → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations vk →
  ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension vk n

def GroundChartTheoremFromAmbient : AmbientStatement.{u} := fun _ _ g Ω _ _ _ _ =>
  IsAmbientFieldOfGround g Ω → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE Ω → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate g.vE Ω → LocalUniformizationAtFiniteTypeSubfields g Ω → HasChartsAfterGaussExtensionOfHypotheses g.vE

def GroundChartTheoremAtAllGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def ResidueCharResolutionImpliesGroundChartTheorem : Prop := Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → GroundChartTheoremAtAllGrounds.{u}

end Desingularization.SemistableReduction.LevelIdeals
