import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.BoundedNonunits
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations)

def LocalToroidalization {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p],
    NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

theorem LocalToroidalization.apply_of_charP {kk : Type u} [Field kk] {g : RankOneBase kk} (h : LocalToroidalization g) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (rft : NormalizationIsFG g.vE)
    (h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE) (h2 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE) (h3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE) (h4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE) (h5 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE) (h6 : HasBoundedNonunitsAndRankOneGenerizations g.vE) (n : ℕ) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n := h p rft h1 h2 h3 h4 h5 h6 n

end Desingularization.SemistableReduction.LevelIdeals
