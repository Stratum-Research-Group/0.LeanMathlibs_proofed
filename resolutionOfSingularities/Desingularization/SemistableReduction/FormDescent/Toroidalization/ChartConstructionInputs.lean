import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ChartLemmas
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExistsCommonCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)
open Desingularization.SemistableReduction.TerminalPresentations

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure ChartConstructionInputs : Prop where
  nbl2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk
  gamF : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointProperties vk
  torSplit : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusSplitsByWeights vk
  locusIdl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.GoodAndSemistableLociOpen vk
  locKeep : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure vk
  modelUp : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.StableIdealOnModelDescends vk
  seeCalc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties vk
  stableOps : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.StableUnderIdealOperations vk
  locEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLocalization vk
  sysEx : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsCubeSystem vk
  pSlice : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.PatchingAlongSliceForAllFrames vk

end

def ChartConstructionInputsOfToricRefinement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → ExistsSemistableMonomialRefinement g → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FramedRingVocabulary g.vE → ChartConstructionInputs g.vE

def InvariantFieldAndBallPropertiesCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → InvariantFieldAndBallLemmas g.vE

def LocalUniformizationAtTorusInvariantValuations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties g.vE → HasBoundedNonunitsAndRankOneGenerizations g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n

def PreparationExistsOfLocalUniformization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → InvariantFieldAndBallLemmas g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n

def PushedSetupExistsWithInvariantBall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → ValuationFullness g.vE → InvariantFieldAndBallLemmas g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE

def UpwardChartOfToricRefinement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n

def ExistsCommonCenterOfGaussExtensionsCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE

def DownwardGenerationOfLocalBlowup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE

def StabilizationOfUpwardAndDownwardCharts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n

def TorusCarriedByInvariantRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE

def ExistsGoodModelOfInvariantChartCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE

def CubeChartExistenceOfStabilization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → ChartConstructionInputs g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n

def GoodChartsOfStrictness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → ChartConstructionInputs g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfLogCoordinates g.vE

def CubeChartsOfStrictness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → ChartConstructionInputs g.vE → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsNearbyBoundingIdealForAllFrames g.vE → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfCube g.vE

theorem chartsAtGaussValuation_of_logCoordinatesOrCube {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (n : ℕ) (hL : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfLogCoordinates g.vE) (hC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSeeingModelOfCube g.vE) : ChartsAtGaussValuation g n := by
  intro A m hn hcod hsm w hw η hg hηc hne J hJ
  rcases hL A hn w hw η hg hne J hJ with h | h
  · exact hG A w hw η hηc J hJ h
  · exact hC A m hcod hsm w hw J hJ h

theorem chartsAtGaussValuationOfPremises_of_cubeCharts (hL : CubeSystemConditions.{u}) (hClosedBlockConds : CubeSystemClosedBlockConditions.{u}) (hLv : FormLevelConditions.{u}) (hFramedRingStatementsHold : FramedRingProperties.{u}) (hToricRefinement : ToricRefinementOfLocalChartInputs.{u}) (hLocalBlowupStatementsHold : LocalBlowupProperties.{u})
    (hInvariantBallAndPush : InvariantBallAndPushProperties.{u}) (hCL : ChartConstructionInputsOfToricRefinement.{u}) (hInvariantFieldBallCharP : InvariantFieldAndBallPropertiesCharP.{u}) (hE : LocalUniformizationAtTorusInvariantValuations.{u}) (hPr : PreparationExistsOfLocalUniformization.{u}) (hUp : PushedSetupExistsWithInvariantBall.{u}) (hUC : UpwardChartOfToricRefinement.{u})
    (hLU : ExistsCommonCenterOfGaussExtensionsCharP.{u}) (hDG : DownwardGenerationOfLocalBlowup.{u}) (hUpDownChartStabilization : StabilizationOfUpwardAndDownwardCharts.{u}) (hTC : TorusCarriedByInvariantRing.{u}) (hKummerMonomialization : ExistsGoodModelOfInvariantChartCharP.{u}) (hLS : CubeChartExistenceOfStabilization.{u})
    (hCG : GoodChartsOfStrictness.{u}) (hCC : CubeChartsOfStrictness.{u}) : ChartsAtGaussValuationOfPremises.{u} (fun _ _ g => LocalToroidalization g) := by
  intro p _ kk _ _ _ g rft ssr t st n
  have L : LocalChartInputs g.vE := hL p kk g rft
  have LB : LocalChartAlgebraHypotheses g.vE := hClosedBlockConds p kk g rft
  have Lv : FormLevelLemmas g.vE := hLv p kk g rft
  have S0 : FramedRingVocabulary g.vE := hFramedRingStatementsHold p kk g rft L LB Lv
  have kt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n := t.apply_of_charP p rft S0.gr S0.gext S0.reg S0.algW S0.torFam ⟨Lv.mBd, LB.krull⟩ n
  have tor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE := hToricRefinement p kk g rft L LB Lv S0
  have S2 : ChartsToModels g.vE := hLocalBlowupStatementsHold p kk g rft L LB Lv S0
  have hValuationFullness : ValuationFullness g.vE := hInvariantBallAndPush p kk g rft L LB Lv S0
  have hInvariantFieldAndBallLemmas : InvariantFieldAndBallLemmas g.vE := hInvariantFieldBallCharP p kk g rft L LB Lv S0
  have CL : ChartConstructionInputs g.vE := hCL p kk g rft ssr L LB S0
  have elu : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalUniformizationAtTorusInvariant g.vE n := hE p kk g rft S0.gr S0.gext ⟨Lv.mBd, LB.krull⟩ n
  have pr : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsPreparedChart g.vE n := hPr p kk g rft L LB Lv S0 hInvariantFieldAndBallLemmas n elu
  have up : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGaussExtensionLift g.vE := hUp p kk g rft L LB Lv S0 hValuationFullness hInvariantFieldAndBallLemmas
  have uc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension g.vE n := hUC p kk g rft L LB Lv S0 tor n kt
  have lu : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsCommonCenterOfGaussExtensions g.vE := hLU p kk g rft L LB Lv S0
  have dg : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsDescendedRegularChart g.vE := hDG p kk g rft L LB S0 S2
  have ks : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsStableChartOnGaussExtension g.vE n := hUpDownChartStabilization p kk g rft L LB Lv S0 up lu dg n pr uc
  have tc : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusOfCubeIsProduct g.vE := hTC p kk g rft L LB S0
  have km : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsGoodModelOfInvariantChart g.vE := hKummerMonomialization p kk g rft L LB S0 S2
  have ls : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube g.vE n := hLS p kk g rft L LB Lv S0 S2 CL tc km n ks
  exact chartsAtGaussValuation_of_logCoordinatesOrCube g n ls (hCG p kk g rft L LB CL st) (hCC p kk g rft L LB CL st)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
