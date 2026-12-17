import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.BoundedNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def StableChartTheoremHahnReformulated : Prop := Desingularization.SemistableReduction.LevelSubrings.StableChartTheoremHahn.{u} → _root_.Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ g κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)

def ExtensionPropertyAtEssFiniteType {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] : Prop :=
  ∀ K₀ : IntermediateField g.Eb Ω, Algebra.EssFiniteType g.Eb K₀ → Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty K₀

def FrameTheoremOfHahnFieldInputs : Prop := _root_.Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ g κ _ _ _ p => ∀ [Fact p.Prime] [CharP g.Eb p],
  _root_.Desingularization.SemistableReduction.LevelSubrings.IsAmbientField g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartStableWithDistinguishedCoordinate g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtensionPropertyAtEssFiniteType g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) →
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
  ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

def FrameTheoremOfAlgebraicInputs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE →
    ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
