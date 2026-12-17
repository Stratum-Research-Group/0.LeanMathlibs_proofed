import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ChartLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.PreparedChartOfLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChartOnPushedGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CommonCenterOfGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DescendedRegularChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableChartOnGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusExpansionOfCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodModelOfInvariantChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExtensionsAndTori
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelOfLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.SeparatingTranscendenceBasis.InvariantFieldSeparatingBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SmallFiberBallInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledBallsAndStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedValuation
import Desingularization.SemistableReduction.FormDescent.Toroidalization.ChartConstructionInputs
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvariantFieldSeparatingBasis
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG HasBoundedNonunitsAndRankOneGenerizations FieldExtensionProperty FieldExtensionPropertyPosChar)
universe u

theorem preparationExistsOfLocalUniformization : PreparationExistsOfLocalUniformization.{u} := fun _ _ _ _ _ _ _ _ L LB _ S0 hInvBall n hK =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsPreparedChart_of_localUniformization n L.base LB.ptF L.hCoeffSpan S0.gr S0.algW S0.reg hInvBall.invariant_field_separable hInvBall.translationBallInvariant
    hInvBall.ballStd hInvBall.pushedValuationInvariant hK

theorem pushedSetupExistsWithInvariantBall : PushedSetupExistsWithInvariantBall.{u} := fun _ _ _ _ _ _ _ _ L _ Lv S0 hPushSetup hInvBall =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsGaussExtensionLift_of_gaussExtensionProperties L.base hPushSetup.ballCar hInvBall.pushEx S0.gext S0.reg hPushSetup.ballGaussPointProperties S0.gr L.hSeriesExtension
    Lv.transLev

theorem upwardChartOfToricRefinement : UpwardChartOfToricRefinement.{u} := fun _ _ _ _ _ _ _ _ L _ Lv S0 hTo n hVisibleCharts =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsChartOnPushedGaussExtension n hVisibleCharts hTo S0.gext S0.algW L.hSeriesExtension L.base Lv.levEx

theorem existsCommonCenterOfGaussExtensionsCharP : ExistsCommonCenterOfGaussExtensionsCharP.{u} := fun _ _ _ _ _ _ _ _ L LB _ S0 =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsCommonCenterOfGaussExtensions L.base S0.gext L.keep LB.gauss

theorem downwardGenerationOfLocalBlowup : DownwardGenerationOfLocalBlowup.{u} := fun _ _ _ _ _ _ _ _ L _ S0 S2 =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsDescendedRegularChart L.base S0.reg S2.keepDown S2.local_blowup

theorem stabilizationOfUpwardAndDownwardCharts : StabilizationOfUpwardAndDownwardCharts.{u} :=
  fun _ _ _ _ _ _ _ _ L LB _ S0 hUE hLU hDG n hPE hUC =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsStableChartOnGaussExtension n hPE hUE hUC hLU hDG S0.reg S0.gext L.base L.keep LB.gauss L.hCoeffSpan

theorem torusCarriedByInvariantRing : TorusCarriedByInvariantRing.{u} := fun _ _ _ _ _ _ _ _ L LB _ =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.torusExpansionProperties_of_coeffSpanProperties LB.tor L.hCoeffSpan L.hSeriesExtension

theorem existsGoodModelOfInvariantChartCharP : ExistsGoodModelOfInvariantChartCharP.{u} := fun _ _ _ _ _ _ _ _ L LB S0 S2 =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsGoodModelOfInvariantChart L.base LB.idls LB.ptF LB.model LB.chF S2.local_blowup S2.modelAt S0.reg

theorem cubeChartExistenceOfStabilization : CubeChartExistenceOfStabilization.{u} := fun _ _ _ _ _ _ _ _ L LB _ S0 S2 CL hTC hKM n hStableChart =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.of_existsStableChartOnGaussExtension n L.base LB.idls LB.normalized_blowup LB.ptF LB.model LB.var L.existsUniqueGaussPoint L.gaussPointSeparation CL.gamF
    LB.chF LB.chainLifts' S2.pDataAt CL.torSplit hStableChart hTC hKM
    S0.gext S0.gaussCube S0.cubeCen S2.rhoF L.famL

theorem goodChartsOfStrictness : GoodChartsOfStrictness.{u} := fun _ _ _ _ _ _ _ _ _ LB CL st =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsSeeingModelOfLogCoordinates st CL.locusIdl CL.modelUp CL.seeCalc CL.locKeep CL.stableOps
    CL.locEx LB.var LB.idls LB.normalized_blowup CL.nbl2 LB.ptF LB.model

theorem cubeChartsOfStrictness : CubeChartsOfStrictness.{u} := fun _ _ _ _ _ _ _ _ L _ CL st =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsSeeingModelOfCube L.tower_basic L.famL L.calcu CL.sysEx CL.pSlice
    (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.existsNearbyBoundingIdealOfRankOfCodim_of_forAllFrames _ st)

theorem invariantFieldAndBall_charP : InvariantFieldAndBallPropertiesCharP.{u} := fun p _ kk _ _ _ g _ L _ _ S0 => by
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.invariantFieldSeparatingBasis_of_perfectBaseField g.vE L.hCoeffSpan, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.smallFiberBallInvariant_of_weightedBoundProperties g.vE S0.gr L.hSeriesExtension,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsBallAndStandardEtale g.Eb,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsPushedValuation_of_weightedBoundProperties g.Eb S0.gr L.hCoeffSpan L.hSeriesExtension L.base,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.pushedValuationInvariant_of_weightedBoundProperties g.Eb S0.gr L.hCoeffSpan L.hSeriesExtension⟩

theorem chartsAtGaussValuationOfPremises_localToroidalization (hL : CubeSystemConditions.{u}) (hClosedBlockConds : CubeSystemClosedBlockConditions.{u}) (hLv : FormLevelConditions.{u})
    (hFramedRingStatementsHold : FramedRingProperties.{u}) (hToricRefinement : ToricRefinementOfLocalChartInputs.{u}) (hLocalBlowupStatementsHold : LocalBlowupProperties.{u})
    (hInvariantBallAndPushStatements : InvariantBallAndPushProperties.{u}) (hCL : ChartConstructionInputsOfToricRefinement.{u}) (hE : LocalUniformizationAtTorusInvariantValuations.{u}) :
    ChartsAtGaussValuationOfPremises.{u} (fun _ _ g => LocalToroidalization g) :=
  chartsAtGaussValuationOfPremises_of_cubeCharts hL hClosedBlockConds hLv hFramedRingStatementsHold hToricRefinement hLocalBlowupStatementsHold hInvariantBallAndPushStatements hCL invariantFieldAndBall_charP hE preparationExistsOfLocalUniformization pushedSetupExistsWithInvariantBall
    upwardChartOfToricRefinement existsCommonCenterOfGaussExtensionsCharP downwardGenerationOfLocalBlowup stabilizationOfUpwardAndDownwardCharts torusCarriedByInvariantRing
    existsGoodModelOfInvariantChartCharP cubeChartExistenceOfStabilization goodChartsOfStrictness cubeChartsOfStrictness

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
