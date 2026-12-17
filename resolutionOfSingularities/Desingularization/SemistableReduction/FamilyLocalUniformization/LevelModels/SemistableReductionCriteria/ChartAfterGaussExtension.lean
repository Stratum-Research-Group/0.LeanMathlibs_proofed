import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GroundExtensionByInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.BoundedNonunits
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def GroundExistsChartAfterGaussExtension {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p],
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def ForallGroundsExistsChartAfterGaussExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def ExistsChartAfterGaussExtensionImplication : Prop := Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallGroundsExistsChartAfterGaussExtension.{u}

def LocalCubeRefinementOfChartAfterGaussExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n

def ExistsBoundingIdealNearClassOfChartAfterGauss : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsBoundingIdealNearClassOfDimLe g.vE n

theorem taylorConditionAtGround_of_uniform (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForallGroundsExistsChartAfterGaussExtension.{u}) {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g :=
  fun p _ _ _ => h p kk g

theorem GroundExistsChartAfterGaussExtension.apply {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g) (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (rft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE)
    (h1 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE) (h2 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE) (h3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE) (h4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE) (h5 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE) (h6 : Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE) (n : ℕ) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n :=
  h p rft h1 h2 h3 h4 h5 h6 n

theorem groundExtensionProperty_of_chartAfterGaussExtension (hChartAfterGauss : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartAfterGaussExtensionImplication.{u}) (hLC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementOfChartAfterGaussExtension.{u}) (hCh : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBoundingIdealNearClassOfChartAfterGauss.{u}) (hSt : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictSemistableOfAlgClosed.{u}) (hLo : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CodimRankPatchingConditions.{u}) (hI : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtendsEquivalenceOnSectorByInduction.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExtensionPropertyOfFieldExtensionProperty.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.groundExtensionProperty_of_induction (fun _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g) (fun hR _ _ _ _ _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.taylorConditionAtGround_of_uniform (hChartAfterGauss hR) g) hLC hCh hSt hLo hI

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
