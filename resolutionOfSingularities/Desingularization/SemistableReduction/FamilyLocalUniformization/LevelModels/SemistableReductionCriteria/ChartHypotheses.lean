import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.LocalCubeRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GaussValuationCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExistsCommonCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure ChartLemmaHypotheses : Prop where
  nbl2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk
  gaussPointProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointProperties vk
  torSplit : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusSplitsByWeights vk
  locusIdl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen vk
  locKeep : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure vk
  modelUp : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StableIdealOnModelDescends vk
  seeCalc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties vk
  stableOps : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations vk
  locEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization vk
  sysEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeSystem vk
  pSlice : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames vk

structure InvariantFieldAndPushedValuationProperties : Prop where
  invariantFieldSeparatingBasis : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.InvariantFieldSeparatingBasis vk
  translationBallInvariant : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc vk
  ballStd : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsBallAndStandardEtale vk
  pushEx : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsPushedValuation vk
  pushedValuationInvariant : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PushedValuationInvariant vk

end

def ChartLemmaHypothesesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsSemistableRefinement g → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypotheses g.vE

def InvariantFieldAndPushedValuationPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationProperties g.vE

def LocalUniformizationAtTorusInvariantImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → Desingularization.SemistableReduction.LevelSubrings.HasBoundedNonunitsAndRankOneGenerizations g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n

def ExistsPreparedChartImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationProperties g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n

def ExistsGaussExtensionLiftImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE

def ExistsChartOnPushedGaussExtensionImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n

def ExistsCommonCenterOfGaussExtensionsImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE

def ExistsDescendedRegularChartImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE

def ExistsStableChartOnGaussExtensionImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n

def TorusOfCubeIsProductImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE

def ExistsGoodModelOfInvariantChartImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE

def LogCoordinatesOrCubeImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypotheses g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n

def ExistsSeeingModelOfLogCoordinatesImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypotheses g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfLogCoordinates g.vE

def ExistsSeeingModelOfCubeImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypotheses g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfCube g.vE

theorem chartsAtValuation_of_cubeForm {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (n : ℕ) (hL : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfLogCoordinates g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfCube g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationCharts g n := by
  intro A m hn hcod hsm w hw η hg hηc hne J hJ
  rcases hL A hn w hw η hg hne J hJ with h | h
  · exact hG A w hw η hηc J hJ h
  · exact hC A m hcod hsm w hw J hJ h

theorem chartsAtValuation_of_chartLemmaHypotheses (hL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerPropertiesForAllValuedGrounds.{u}) (hChartAndBlowup : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupPropertiesForAllValuedGrounds.{u}) (hLv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionPropertiesForAllValuedGrounds.{u}) (hCubeSystemBasic : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicPropertiesForAllValuedGrounds.{u}) (hToricRefinement : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToricRefinementImplication.{u}) (hModelsFromCharts : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsPropertiesForAllValuedGrounds.{u})
    (hFullValuationAllGrounds : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationPropertiesForAllValuedGrounds.{u}) (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypothesesForAllValuedGrounds.{u}) (hInvariantFieldPushedVal : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationPropertiesForAllValuedGrounds.{u}) (hE : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalUniformizationAtTorusInvariantImplication.{u}) (hPr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsPreparedChartImplication.{u}) (hUp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGaussExtensionLiftImplication.{u}) (hUC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartOnPushedGaussExtensionImplication.{u})
    (hLU : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonCenterOfGaussExtensionsImplication.{u}) (hDG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsDescendedRegularChartImplication.{u}) (hStableChartOnGaussExt : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableChartOnGaussExtensionImplication.{u}) (hTC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TorusOfCubeIsProductImplication.{u}) (hKM : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodModelOfInvariantChartImplication.{u}) (hLS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogCoordinatesOrCubeImplication.{u})
    (hCG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingModelOfLogCoordinatesImplication.{u}) (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingModelOfCubeImplication.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} (fun _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g) := by
  intro p _ kk _ _ _ g rft ssr t st n
  have L : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE := hL p kk g rft
  have LB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE := hChartAndBlowup p kk g rft
  have Lv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE := hLv p kk g rft
  have S0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE := hCubeSystemBasic p kk g rft L LB Lv
  have kt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n := t.apply p rft S0.gr S0.gext S0.reg S0.algW S0.torFam ⟨Lv.mBd, LB.krull⟩ n
  have tor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE := hToricRefinement p kk g rft L LB Lv S0
  have S2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE := hModelsFromCharts p kk g rft L LB Lv S0
  have hFullValuation : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE := hFullValuationAllGrounds p kk g rft L LB Lv S0
  have hInvFieldPushedValuation : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationProperties g.vE := hInvariantFieldPushedVal p kk g rft L LB Lv S0
  have CL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypotheses g.vE := hCL p kk g rft ssr L LB S0
  have elu : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n := hE p kk g rft S0.gr S0.gext ⟨Lv.mBd, LB.krull⟩ n
  have pr : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n := hPr p kk g rft L LB Lv S0 hInvFieldPushedValuation n elu
  have up : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE := hUp p kk g rft L LB Lv S0 hFullValuation hInvFieldPushedValuation
  have uc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n := hUC p kk g rft L LB Lv S0 tor n kt
  have lu : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE := hLU p kk g rft L LB Lv S0
  have dg : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE := hDG p kk g rft L LB S0 S2
  have ks : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n := hStableChartOnGaussExt p kk g rft L LB Lv S0 up lu dg n pr uc
  have tc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE := hTC p kk g rft L LB S0
  have km : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE := hKM p kk g rft L LB S0 S2
  have ls : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n := hLS p kk g rft L LB Lv S0 S2 CL tc km n ks
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsAtValuation_of_cubeForm g n ls (hCG p kk g rft L LB CL st) (hCC p kk g rft L LB CL st)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
