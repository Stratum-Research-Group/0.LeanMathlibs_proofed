import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GroundExtensionByInduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartTheorem
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ChartAfterGaussExtension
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
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

structure SeriesAndTowerProperties : Prop where
  base : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk
  seriesExpansion_exists : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk
  hSeriesHomExtension : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk
  keep : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk
  qcen : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint vk
  extLev : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExtensionMapsFieldOfDefinitionToPowerSeries vk
  standardTowerProperties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk
  famL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeFamilyProperties vk
  famC : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.FamilyLemmas vk
  calcu : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogTaylorCalculus vk
  cancel : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsCubeOfComp vk
  existsUniqueGaussPoint : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ExistsUniqueGaussPoint vk
  gaussPointSeparation : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.GaussPointSeparation vk

structure ChartAndBlowupProperties : Prop where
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
  normalizedBlowup_properties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk
  normFin : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk
  valuation_point : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk
  valTest : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest vk
  var : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk
  chainProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainProperties vk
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
  cube_point_normalizedBlowup_properties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeBlowupLiesOverBlowup vk
  sncRef : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsStableSncRefinement vk
  stability : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StabilityProperties vk
  subm : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogSubmersiveOfUnitLogJacobian vk
  tor : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties vk
  wordCube : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeWordsExtend vk
  selfModel : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk
  cube_properties : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeProperties vk

structure FieldOfDefinitionProperties : Prop where
  transLev : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk
  contrFGle : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ContractionFGOfConstantMem vk
  etale_series_have_coeffs_in_fieldOfDefinition : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EtaleSeriesHaveCoeffsInFieldOfDefinition vk
  mBd : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormBoundOfNonunitsAtLocalization vk
  yPrime : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.FreeParameterPrime vk
  levEx : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition vk

structure CubeSystemBasicProperties : Prop where
  gr : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedBoundProperties vk
  bdUp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedOnBlowupAndDivisors vk
  gext : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties vk
  reg : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SemistableChartLogCoordinates vk
  axComp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallIsProductOfAxes vk
  algW : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords vk
  torFam : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VariableTorusIsFamily vk
  torKeep : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusMapsCoeffsIntoOfBasisTori vk
  liftVars : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar (k := k)
  varsSnoc : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VarsSnocOfIntermediateField (k := k)
  axisUp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AdjoinVariablesPreservesCoordinateLine vk
  centreEx : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfValuation vk
  gaussCube : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes vk
  cubeCen : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CenterMemSpecNormalizationOnCubeAndBlowup vk
  copyIso : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeUniqueUpToRelabelling vk
  normCont : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormsContinuousAlongGaussPoints vk

structure ModelsFromChartsProperties : Prop where
  chartFromBlowup : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup vk
  keepDown : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.MapsCoeffsIntoDescends vk
  visDown : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends vk
  modelAt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PreservedIdealFromStableIdeal vk
  pDataAt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChainDataAtGaussPoint vk
  unitMon : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointInvariantOfUnitRadius vk
  condBall : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff vk
  rhoF : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization vk
  rhoBall : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LogBallRingProperty vk
  keepNorm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PreservesNormalizationLocalizations vk
  keepUp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledDeformationMapsCoeffsIntoNormalization vk
  awayNormal : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AwayCoherentNormalLocalization vk
  denBd' : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledMapsCoeffsIntoOfDenominatorDividingPow vk

structure FullValuationProperties : Prop where
  ballGaussPointProperties : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties vk
  ballCar : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried vk

structure LocalCubeRefinementIngredients : Prop where
  lcMon : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfMonomialPoint vk
  cells : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition vk
  homComp : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents vk
  axSet : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists vk
  axFin : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves vk

end

def SeriesAndTowerPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE

def ChartAndBlowupPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE

def FieldOfDefinitionPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE

def CubeSystemBasicPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE

def ToricRefinementImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE

def ModelsFromChartsPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE

def FullValuationPropertiesForAllValuedGrounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE

def DirectionConclusionOfBallInvariantImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n

def DirectionConclusionOfNotBallInvariantImplication : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n

def LocalCubeRefinementConditions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementIngredients g.vE

def ExistsThetaCubeOfDirectionConclusions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementIngredients g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n

def LocalConclusionOfNoMonomialPointOfThetaCube : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementIngredients g.vE → ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n

def LocalConclusionAllOfNoMonomialPoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementIngredients g.vE →
      ∀ n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n → Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalCubeRefinementOfDimLe g.vE n

theorem localCharts_of_seriesAndTowerHypotheses (hL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerPropertiesForAllValuedGrounds.{u}) (hChartAndBlowup : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupPropertiesForAllValuedGrounds.{u}) (hLv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionPropertiesForAllValuedGrounds.{u}) (hCubeSystemBasic : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicPropertiesForAllValuedGrounds.{u}) (hToricRefinement : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToricRefinementImplication.{u}) (hModelsFromCharts : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsPropertiesForAllValuedGrounds.{u})
    (hFullValuationAllGrounds : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationPropertiesForAllValuedGrounds.{u}) (h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DirectionConclusionOfBallInvariantImplication.{u}) (h4 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DirectionConclusionOfNotBallInvariantImplication.{u}) (hLocalCubeIngredientsHold : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementConditions.{u}) (hθ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsThetaCubeOfDirectionConclusions.{u}) (hAx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalConclusionOfNoMonomialPointOfThetaCube.{u}) (hTop : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalConclusionAllOfNoMonomialPoint.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementOfChartAfterGaussExtension.{u} := by
  intro p _ kk _ _ _ g rft t n
  have L : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerProperties g.vE := hL p kk g rft
  have LB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupProperties g.vE := hChartAndBlowup p kk g rft
  have Lv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionProperties g.vE := hLv p kk g rft
  have S0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicProperties g.vE := hCubeSystemBasic p kk g rft L LB Lv
  have kt : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartAfterGaussExtension g.vE n := t.apply p rft S0.gr S0.gext S0.reg S0.algW S0.torFam ⟨Lv.mBd, LB.krull⟩ n
  have tor : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricRefinement g.vE := hToricRefinement p kk g rft L LB Lv S0
  have S2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsProperties g.vE := hModelsFromCharts p kk g rft L LB Lv S0
  have hFullValuation : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationProperties g.vE := hFullValuationAllGrounds p kk g rft L LB Lv S0
  have hLocalCubeIngredients : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalCubeRefinementIngredients g.vE := hLocalCubeIngredientsHold p kk g rft L LB Lv S0 S2
  have k3 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfBallInvariant g.vE n := h3 p kk g rft L Lv S0 tor S2 hFullValuation n kt
  have k4 : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant g.vE n := h4 p kk g rft L Lv S0 tor S2 hFullValuation n kt
  have th : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube g.vE n := hθ p kk g rft L S0 S2 hLocalCubeIngredients n k3 k4
  have ax : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalConclusionOfNoMonomialPoint g.vE n := hAx p kk g rft S0 hLocalCubeIngredients n th
  exact hTop p kk g rft L S0 S2 hLocalCubeIngredients n ax

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
