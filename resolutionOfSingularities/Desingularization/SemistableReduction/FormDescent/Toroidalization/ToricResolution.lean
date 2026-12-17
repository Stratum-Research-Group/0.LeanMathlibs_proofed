import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ChartAndTowerPrerequisites
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.ValuationTowerLemmas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CubeFamilyProperties
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharResolutionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalUniformizationTorusInvariant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogTaylorCalculusConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ChartAfterGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NoMonomialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LocalCubeRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ThetaCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationLocalRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PurelyTranscendentalAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogChartConditions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputsOfSemistableRefinement
import Desingularization.SemistableReduction.FormDescent.ToricChartRefinement.FramedRings
import Desingularization.SemistableReduction.FormDescent.ToricChartRefinement.ToricChartRefinement
import Desingularization.SemistableReduction.FormDescent.ToricChartRefinement.LocalBlowups
import Desingularization.SemistableReduction.FormDescent.ToricChartRefinement.InvariantBallAndPush
import Desingularization.SemistableReduction.FormDescent.CellGluing.CoordinateGluing
import Desingularization.SemistableReduction.FormDescent.CellGluing.CoordinateTheta
import Desingularization.SemistableReduction.FormDescent.CellGluing.Cells
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionOfResidueChar
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.ChartConstructionInputs
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalChartInputs
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.Toroidalization.LocalToroidalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.FormDescentHypothesis
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelSubrings (NormalizationIsFG)

def ToricResolutionOfToricRefinement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    VertexValuationFinitenessAt g.vE → ExistsSemistableMonomialRefinement g → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SemistableRefinementExists g.vE

theorem cubeSystemConditions_of_formDescent (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : CubeSystemConditions.{u} := fun p _ kk _ _ _ g rft =>
  localChartInputs_of_semistableCoordinateHypotheses g (algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (h p kk g rft)) (semistableCoordinateHypotheses_of_level g (h p kk g rft))

theorem cubeSystemClosedBlockConditions_of_toricResolution (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) (hT : ToricResolutionOfToricRefinement.{u}) (hS : SemistableRefinementOfMonomialization.{u}) (hK : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman) :
    CubeSystemClosedBlockConditions.{u} := fun p _ kk _ _ _ g rft =>
  localChartAlgebraHypotheses_of_semistableRefinementExists g (algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (h p kk g rft)) (semistableCoordinateHypotheses_of_level g (h p kk g rft))
    (hT p kk g rft (hS hK p kk g rft))

theorem formLevelConditions_of_formDescent (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : FormLevelConditions.{u} := fun p _ kk _ _ _ g rft =>
  have l := h p kk g rft
  { transLev := l.transLev, contrFGle := l.contrFGle, etale_series_of_level := l.etale_series_of_form, mBd := l.mBd,
    yPrime := l.yPrime, levEx := l.levEx }

theorem localCubeRefinement_of_toricResolution (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) (hT : ToricResolutionOfToricRefinement.{u}) (hS : SemistableRefinementOfMonomialization.{u}) (hK : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman)
    (hEx : AmbientFieldsExist.{u}) (hBig : AmbientFieldsSatisfyAxioms.{u}) (hE : EmbedsIntoAmbientFields.{u}) : CubeSystemConditionOfLocalToroidalization.{u} :=
  localCubeRefinement_of_cubeSystemInputs (cubeSystemConditions_of_formDescent h) (cubeSystemClosedBlockConditions_of_toricResolution h hT hS hK) (formLevelConditions_of_formDescent h) framedRingProperties
    (toricChartRefinement_of_embedsIntoAmbientFields hEx hBig hE) localBlowupProperties invariantBallAndPushProperties coordinateCaseInvariantBall coordinateCasePushed
    cellProperties coordinateThetaOfCells coordinateGluingOfCells cubeSystemConditionOfInputs

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
