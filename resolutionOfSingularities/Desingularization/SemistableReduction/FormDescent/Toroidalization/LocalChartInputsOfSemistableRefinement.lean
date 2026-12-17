import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ChartAndTowerPrerequisites
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.StandingHypotheses
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Desingularization.SemistableReduction.FormDescent.Toroidalization.ChartConstructionInputs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusSplittingByWeights
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeTowerExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableSncRefinement
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.FormDescentHypothesis
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem localChartInputs_of_semistableCoordinateHypotheses {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE)
    (hL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.SemistableCoordinateHypotheses g.vE) : LocalChartInputs g.vE where
  base := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.satisfies_specLocalization g.vE hE
  hCoeffSpan := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.seriesExpansionExists g.vE hE
  hSeriesExtension := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.seriesExpansionUnique g.vE hE
  keep := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.coeffPreservationProperties g.vE hE
  qcen := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubePointLiesOverUniquePoint g.vE hE
  extLev := hE.fam.extLev
  tower_basic := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.standardProperties g.vE hE
  famL := (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE hE).cubeFamilyProperties
  famC := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.familyLemmas g.vE hE
  calcu := (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE hE).logTaylorCalculus
  cancel := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.isCube_of_comp g.vE hE
  existsUniqueGaussPoint := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.globalCoveringProperty g.vE hE
  gaussPointSeparation := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.globalExtensionProperty g.vE hE

theorem localChartAlgebraHypotheses_of_semistableRefinementExists {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE)
    (hL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.SemistableCoordinateHypotheses g.vE) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SemistableRefinementExists g.vE) : LocalChartAlgebraHypotheses g.vE where
  closeGen := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.extendByClosureProperties g.vE hE
  gChartGood := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.pointsOfLogChartGood g.vE hE
  gDimPt := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.dimensionFormulaPoint g.vE hE
  gExpInj := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.exponentEqZeroOfIsUnitTerm g.vE hE
  gGoodChart := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.logChartNearGoodPoint g.vE hE
  gMLocal := hE.taylorStableIdealEqSpan
  gMonoForm := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.monomialEqUnitMulTerm g.vE hE
  gReparam := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.gaussNormCoeffSpanOfSubstReparam g.vE hE
  gSepBasis := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.logCoordIsSeparatingTranscendenceBasis g.vE hE
  gTaylorPt := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.taylorMapExistsUnique g.vE hE
  grad := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.satisfies_grading g.vE hE
  icl := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.integralClosureOfIdealProperties g.vE hE
  krull := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.krullDomainProperty g.vE hE
  idls := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.idealSheafProperties g.vE hE
  model := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.modelProperties g.vE hE
  normalized_blowup := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupProperties g.vE hE
  normFin := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizationFinite g.vE hE
  ptF := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.valuationPointProperties g.vE hE
  valTest := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.valuativeTest g.vE hE
  var := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.varietyProperties g.vE hE
  chF := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.chainProperties g.vE hE
  chainLifts' := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.chainLiftsToBlowup g.vE hE
  commBall := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.moveCommutesWithBall g.vE hE
  diffExt' := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.existsDiffIdealOfStrictlyStable g.vE hE
  extUp := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.strictlyStableIdealExtends g.vE hE
  gauss := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.gaussNormProperties g.vE hE
  goodDesc := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.goodnessDescendsFromGenericTranslate g.vE hE
  homCoord := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.existsHomogeneousLogCoord g.vE hE
  monoQuot := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.monomial_isQuotient_of_stableIdeals g.vE hE
  qCharts := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeChartsOverPrincipalChart g.vE hE
  qGrad := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeGradingDetermined g.vE hE
  coherent_normalized_blowup := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeBlowupLiesOverBlowup g.vE hE
  sncRef := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StrictlyStableIdealExtends.existsStableSncRefinement g.vE (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.satisfies_specLocalization g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.varietyProperties g.vE hE) (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.idealSheafProperties g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupProperties g.vE hE) (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.modelProperties g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.extendByClosureProperties g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.stabilityProperties g.vE hE) (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.chainLiftsToBlowup g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.blowup_blowup_isStableBlowup g.vE hE)
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.goodLocusIsOpen g.vE hE) hT
  stabF := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.stabilityProperties g.vE hE
  subm := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.logSubmersiveOfUnitLogJacobian g.vE hE
  tor := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.torusActionProperties g.vE hE
  wordCube := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeOfWord g.vE hE
  selfModel := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.variety_isAdmissibleBlowup g.vE hE
  cube_properties := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeProperties g.vE hE

theorem chartConstructionInputs_of_localChartInputs {kk : Type u} [Field kk] (g : RankOneBase kk) (hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE)
    (hL : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.SemistableCoordinateHypotheses g.vE) (L : LocalChartInputs g.vE) (S0 : FramedRingVocabulary g.vE) : ChartConstructionInputs g.vE where
  nbl2 := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupUniversalProperty g.vE hE
  gamF := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.gaussPointProperties g.vE hE
  torSplit := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.torusSplitsByWeights_of_weightedBoundProperties g.vE S0.gr L.hCoeffSpan L.hSeriesExtension
  locusIdl := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.goodLocus_and_semistableLocus_isOpen g.vE hE
  locKeep := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.localization_preserves_structure g.vE hE
  modelUp := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.stableIdeal_on_model_descends g.vE hE
  seeCalc := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.principalizationRelationProperties g.vE hE
  stableOps := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.stable_under_idealOperations g.vE hE
  locEx := Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.exists_localization g.vE hE
  sysEx := (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE hE).existsCubeSystem
  pSlice := (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.cubeTowerInputs g.vE hE).patchingAlongSliceForAllFrames

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
