import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FreeParameterPrime
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ChartDescentRegularRadii
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ValuationCentersAndLocalizations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateShiftExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NonunitNormBound
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)
open Desingularization.SemistableReduction.TerminalPresentations

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure LocalChartInputs : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk
  hCoeffSpan : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk
  hSeriesExtension : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk
  keep : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk
  qcen : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint vk
  extLev : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExtensionMapsFieldOfDefinitionToPowerSeries vk
  tower_basic : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk
  famL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeFamilyProperties vk
  famC : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FamilyLemmas vk
  calcu : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus vk
  cancel : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp vk
  existsUniqueGaussPoint : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ExistsUniqueGaussPoint vk
  gaussPointSeparation : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GaussPointSeparation vk

structure LocalChartAlgebraHypotheses : Prop where
  closeGen : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties vk
  gChartGood : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PointsOfLogChartGood vk
  gDimPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.DimensionFormulaPoint vk
  gExpInj : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentEqZeroOfIsUnitTerm vk
  gGoodChart : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk
  gMLocal : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms vk
  gMonoForm : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk
  gReparam : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.GaussNormCoeffSpanOfSubstReparam vk
  gSepBasis : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogCoordIsSeparatingTranscendenceBasis vk
  gTaylorPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk
  grad : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk
  icl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk
  krull : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty vk
  idls : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk
  model : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk
  normalized_blowup : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk
  normFin : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk
  ptF : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk
  valTest : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest vk
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk
  chF : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties vk
  chainLifts' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToBlowup vk
  commBall : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MoveCommutesWithBall vk
  diffExt' : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsDiffIdealOfStrictlyStable vk
  extUp : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends vk
  gauss : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk
  goodDesc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate vk
  homCoord : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord vk
  monoQuot : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialIsQuotientOfStableIdeals vk
  qCharts : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart vk
  qGrad : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeGradingDetermined vk
  coherent_normalized_blowup : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup vk
  sncRef : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsStableSncRefinement vk
  stabF : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StabilityProperties vk
  subm : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveOfUnitLogJacobian vk
  tor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties vk
  wordCube : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeWordsExtend vk
  selfModel : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk
  cube_properties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeProperties vk

end

def CubeSystemConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE

def CubeSystemClosedBlockConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartAlgebraHypotheses g.vE

def FormLevelConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → FormLevelLemmas g.vE

def FramedRingProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE

def ToricRefinementOfLocalChartInputs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE

def LocalBlowupProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE

def InvariantBallAndPushProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → ValuationFullness g.vE

def CoordinateCaseInvariantBall : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → ChartsToModels g.vE → ValuationFullness g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n

def CoordinateCasePushed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → ChartsToModels g.vE → ValuationFullness g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n

def CellProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → LocalChartAlgebraHypotheses g.vE → FormLevelLemmas g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → MonomialCellComponentCases g.vE

def CoordinateThetaOfCells : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → MonomialCellComponentCases g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n

def CoordinateGluingOfCells : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → FramedRingVocabulary g.vE → MonomialCellComponentCases g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n

def CubeSystemConditionOfInputs : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    NormalizationIsFG g.vE → LocalChartInputs g.vE → FramedRingVocabulary g.vE → ChartsToModels g.vE → MonomialCellComponentCases g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n

theorem localCubeRefinement_of_cubeSystemInputs (hL : CubeSystemConditions.{u}) (hClosedBlockConds : CubeSystemClosedBlockConditions.{u}) (hLv : FormLevelConditions.{u}) (hFramedRingStatementsHold : FramedRingProperties.{u}) (hToricRefinement : ToricRefinementOfLocalChartInputs.{u}) (hLocalBlowupStatementsHold : LocalBlowupProperties.{u})
    (hInvariantBallAndPush : InvariantBallAndPushProperties.{u}) (h3 : CoordinateCaseInvariantBall.{u}) (h4 : CoordinateCasePushed.{u}) (hCellStatementsHold : CellProperties.{u}) (hθ : CoordinateThetaOfCells.{u}) (hAx : CoordinateGluingOfCells.{u}) (hTop : CubeSystemConditionOfInputs.{u}) :
    CubeSystemConditionOfLocalToroidalization.{u} := by
  intro p _ kk _ _ _ g rft t n
  have L : LocalChartInputs g.vE := hL p kk g rft
  have LB : LocalChartAlgebraHypotheses g.vE := hClosedBlockConds p kk g rft
  have Lv : FormLevelLemmas g.vE := hLv p kk g rft
  have S0 : FramedRingVocabulary g.vE := hFramedRingStatementsHold p kk g rft L LB Lv
  have kt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n := t.apply_of_charP p rft S0.gr S0.gext S0.reg S0.algW S0.torFam ⟨Lv.mBd, LB.krull⟩ n
  have tor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE := hToricRefinement p kk g rft L LB Lv S0
  have S2 : ChartsToModels g.vE := hLocalBlowupStatementsHold p kk g rft L LB Lv S0
  have hValuationFullness : ValuationFullness g.vE := hInvariantBallAndPush p kk g rft L LB Lv S0
  have hMonomialCellComponentCases : MonomialCellComponentCases g.vE := hCellStatementsHold p kk g rft L LB Lv S0 S2
  have k3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n := h3 p kk g rft L Lv S0 tor S2 hValuationFullness n kt
  have k4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n := h4 p kk g rft L Lv S0 tor S2 hValuationFullness n kt
  have th : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n := hθ p kk g rft L S0 S2 hMonomialCellComponentCases n k3 k4
  have ax : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n := hAx p kk g rft S0 hMonomialCellComponentCases n th
  exact hTop p kk g rft L S0 S2 hMonomialCellComponentCases n ax

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
