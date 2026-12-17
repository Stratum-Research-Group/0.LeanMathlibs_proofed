import Foliation.AllRanks.Local.Assembly.LocalUniformizationAllRanks
import Foliation.AllRanks.Local.Assembly.StrongVGAtCentreFromSteps
import Foliation.AllRanks.Local.Assembly.DenseAmbientChange
import Foliation.AllRanks.Local.LieAlgebroid.GeometricToMatrixBridge
import Foliation.AllRanks.Local.LieAlgebroid.GradingOfResidueData
import Foliation.AllRanks.Local.LieAlgebroid.NonContinuousCase
import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseUniformUnitChart
import Foliation.AllRanks.Local.LieAlgebroid.Dichotomy
import Foliation.AllRanks.Local.Splitting.DescentToBaseField
import Foliation.AllRanks.Local.TerminalCase.TerminalDataExistence
import Foliation.AllRanks.Local.TerminalCase.TerminalDataFromBridgeGivenValuationBounds
import Foliation.AllRanks.Local.TerminalCase.BlockAndParameterChangeExists
import Foliation.AllRanks.Local.TerminalCase.SettingOfData
import Foliation.AllRanks.Local.TerminalCase.TerminalDataRewriting
import Foliation.AllRanks.Local.TerminalCase.SaturationAssembled
import Foliation.AllRanks.Local.TerminalCase.SimplicityAtClosedPoint
import Foliation.AllRanks.Local.TerminalCase.LinearCoeffUniqueness
import Foliation.AllRanks.Local.TowerCharts.TowerChartRational
import Foliation.AllRanks.Local.TowerCharts.RationalChartBlowup
import Foliation.AllRanks.Local.Slicing.SlicingLemmaComplete
import Foliation.AllRanks.Local.Slicing.KummerIntersectionLocality
import Foliation.AllRanks.Local.Slicing.EnlargementGGTransferAtLocalization
import Foliation.AllRanks.Local.Slicing.SliceLemmaParts
import Foliation.AllRanks.Local.Slicing.SliceFlatDerivations
import Foliation.AllRanks.Local.Slicing.SliceDataFromParts
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingHolds
import Foliation.AllRanks.Local.Slicing.SliceChartLift
import Foliation.AllRanks.Local.Slicing.NonzeroDegreeLifting
import Foliation.AllRanks.Local.Slicing.LiftedPolynomialRoots
import Foliation.AllRanks.Local.Slicing.LiftedParametersExist
import Foliation.AllRanks.Local.Slicing.LiftedChartRationalType
import Foliation.AllRanks.Local.IndEtale.NagataAlgebraicClosure
import Foliation.AllRanks.Local.LieAlgebroid.EtaleCoordinatesProof
import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidUnconditional
import Foliation.AllRanks.Local.Slicing.SliceSaturation
import Foliation.AllRanks.Local.Slicing.DerivationRestrictSlice
import Foliation.AllRanks.Local.LieAlgebroid.UnitChartOfCyclicBlocks
import Foliation.AllRanks.Local.LieAlgebroid.CentredUnitCharts
import Foliation.AllRanks.Local.TerminalCase.TerminalChartExists
import Foliation.AllRanks.Local.TerminalCase.ScaledListExists
import Foliation.AllRanks.Local.TerminalCase.SaturationFromTaylorMap
import Foliation.AllRanks.Local.Slicing.GoodAtSlicePrimes
import Foliation.AllRanks.Local.Slicing.TransversalSplitting
import Foliation.AllRanks.Local.Slicing.GoodAtChartSlicePrime
import Foliation.AllRanks.Local.Slicing.SliceWeakGoodness
import Foliation.AllRanks.Local.Slicing.NewChartGGFromExtensionSpan
import Foliation.AllRanks.Local.Assembly.StrongVGAtCentreOfBlowup
import Foliation.AllRanks.Local.LieAlgebroid.ThickTowerUnitChartsExist
import Foliation.AllRanks.Local.Slicing.SliceFoliationRank
import Foliation.AllRanks.Local.Slicing.CompletionAscent
import Foliation.AllRanks.Local.Slicing.RegularFibreOfCompletion
import Foliation.AllRanks.Local.Slicing.DescentFromModulePart
import Foliation.AllRanks.Local.Slicing.DescentExtensionHolds
import Foliation.AllRanks.Local.Slicing.DescentContinuity
import Foliation.AllRanks.Local.Slicing.DescentFreeness

universe u

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid

abbrev ForAllGroundAndValuedField (P : ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], Prop) :
    Prop :=
  ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω], P k Ω

abbrev ForAllGroundValuedAndExtensionField (P : ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E], Prop) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E], P k Ω E

structure RemainingInputs : Prop where

  isFreeStronglyGoodAt_liftedChart : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => LiftedChartIsFreeStronglyGood k Ω

theorem flatConnection_holds : ResidueConnectionsFlat.{u} := normalConnections_of_grading lieAlgebroidFrameDecomposition connectionResidueMatricesGraded
theorem connection_galoisEquivariant_holds : ResidueDataSymmetries.{u} := symmetries_of_gradings lieAlgebroidFrameDecomposition residueStructureConstantsGraded connectionResidueMatricesGraded

variable (H : RemainingInputs.{u})
include H

theorem gradedFreeTangentModule_of_remainingInputs : TangentModuleGradedFree.{u} := logDerivations_gradedFree_with_logBasis
theorem commutingSemisimpleAction_of_remainingInputs : IsotropyActsWithoutNilpotents.{u} := noNilpotents_on_secondNormal
theorem existsThickTowerWithUnitCharts_of_remainingInputs : ExistsThickTowerWithUnitCharts.{u} := existsThickTowerWithUnitCharts
theorem existsUnitChartOfCyclicBlockCompletion_of_remainingInputs : ExistsUnitChartOfCyclicBlockCompletion.{u} := existsUnitChartOfCyclicBlockCompletion_of_centredCharts (existsThickTowerWithCentredUnitCharts_of_uncentred (existsThickTowerWithUnitCharts_of_remainingInputs H))
theorem terminalDataChoices_of_remainingInputs : ForAllGroundValuedAndExtensionField.{u} fun k Ω E _ _ _ _ _ _ => TerminalCase.Statement.TerminalChartExists (k := k) (Ω := Ω) (E := E) := fun _ _ _ _ _ _ _ _ _ => TerminalCase.terminalChartExists_of_existsScaledList TerminalCase.existsScaledList
theorem taylorTransferAtBoundary_of_remainingInputs : ForAllGroundValuedAndExtensionField.{u} fun k Ω E _ _ _ _ _ _ => TerminalCase.TaylorTransferAtBoundary (k := k) (Ω := Ω) (E := E) := fun _ _ _ _ _ _ _ _ _ => TerminalCase.taylorTransfer
theorem foliationDimDrop_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => SliceFoliationFinrankEq k Ω := fun _ _ _ _ _ _ _ => sliceFoliationFinrankEq
theorem slicingOpenConjuncts_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => SliceFoliationRankAndSaturation k Ω := fun k Ω _ _ _ _ _ => sliceFoliationRankAndSaturation_of_parts k Ω (foliationDimDrop_of_remainingInputs H k Ω) sliceTangentSaturated sliceRestrictionMapsToSliceDerivations
theorem completedLogDerivationsFreeStronglyGood_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => CompletedLogDerivationsFreeStronglyGood k Ω := fun k Ω _ _ _ _ _ => completedLogDerivationsFreeStronglyGood_of_closedFibreOfCompletionRegular k Ω (closedFibreOfCompletionRegular k Ω)
theorem goodAtSharpSlicePrime_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => GoodAtSharpSlicePrime k Ω := fun k Ω _ _ _ _ _ => goodAtSharpSlicePrime_of_sliceLogDerivationsExtend k Ω (sliceLogDerivationsExtend_of_sliceTangent k Ω (sliceTangentExtends k Ω) (sliceExtensionContinuous k Ω) (sliceTangentFree k Ω))
theorem slicingGGAtSection_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => SliceFoliationGoodAtSlicePrimes k Ω := fun k Ω _ _ _ _ _ => sliceFoliationGoodAtSlicePrimes_of_transfers (completedLogDerivationsFreeStronglyGood_of_remainingInputs H k Ω) (logDerivationsSplitOffTransversal k Ω) (goodAtSharpSlicePrime_of_remainingInputs H k Ω) goodAtChartSlicePrimeOfSharp
theorem isFreeStronglyGoodAt_liftedChart_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => LiftedChartIsFreeStronglyGood k Ω := H.isFreeStronglyGoodAt_liftedChart

theorem terminalCase_of_remainingInputs : ForAllGroundValuedAndExtensionField.{u} fun k Ω E _ _ _ _ _ _ => TerminalCase.Statement.TerminalCaseConclusion (k := k) (Ω := Ω) (E := E) :=
  fun k Ω E _ _ _ _ _ _ =>
    TerminalCase.l4_T1St_of_l4_TermOfBridgeSt (TerminalCase.terminalData_of_bridge lieAlgebroidFrameDecomposition derivationOrder_and_boundaryBracket flatConnection_holds connection_galoisEquivariant_holds (commutingSemisimpleAction_of_remainingInputs H))
      Foliation.AllRanks.Local.TerminalCase.existsBlockAndParameterChange_holds TerminalCase.settingExists TerminalCase.terminalData_rewritten_after_change_of_basis (terminalDataChoices_of_remainingInputs H k Ω E)
      (TerminalCase.saturation_of_taylor TerminalCase.terminalSpanFreeBracketClosed_holds TerminalCase.isStronglyGood_closedPoint (taylorTransferAtBoundary_of_remainingInputs H k Ω E))
      TowerCharts.towerChartIsRationalType

theorem isFreeStronglyGoodAt_towerChart_of_remainingInputs : ForAllGroundAndValuedField.{u} fun k Ω _ _ _ _ _ => SlicingLemma k Ω := by
  intro k Ω _ _ _ _ _
  have h6r : SliceRemainingConjunctsAfterHenselQuotient k Ω := sliceRankCompletionAndGoodness_of_parts k Ω completionFlatDerivationsDescription (slicingOpenConjuncts_of_remainingInputs H k Ω) (slicingGGAtSection_of_remainingInputs H k Ω)
  have h6 : SliceProperties k Ω := sliceLemma_of_sliceRemainingConjunctsAfterHenselQuotient k Ω h6r
  have hGG : FreeStronglyGoodOfUnitRescaling.{u} k := stronglyGoodRenaming
  have h7 : ThirdGradingLowerRankData k Ω := sliceData_of_weakGoodness_of_stronglyGoodRenaming (derivationAndFlowOnCompletion_holds k Ω) h6 (sliceWeakGoodness_of_sliceFoliation h6) hGG
  have h11 : LiftedParametersExist k Ω := liftedChart_of_algebraicPowerSeriesIsHenselization k Ω IndEtale.algebraicPowerSeries_eq_henselisation
  exact slicingLemma_of_framelessAffineModel_gradedCoverRegularGG k Ω (hypotheses_transfer_to_enlarge k Ω) kummerIntersectionLocal (sliceRemainingConjuncts_of_afterHenselQuotient k Ω h6r)
    (sliceWeakGoodness_of_sliceFoliation h6) hGG (sliceChartMonomialAndEmbedding_of_sliceFoliation k Ω h6) h11
    (liftedChart_isRationalType k Ω (derivationAndFlowOnCompletion_holds k Ω) h7 (sliceListLifts_of_sliceProperties k Ω h6) (liftedPolynomialRoots k Ω) h11) (isFreeStronglyGoodAt_liftedChart_of_remainingInputs H k Ω)
    (fun n ρ => TowerCharts.rationalChartBlowupNoFrame n ρ) (gradedFreeTangentModule_of_remainingInputs H)

theorem rationalChartsExistAllDims_of_remainingInputs : Statement.RationalChartsExistAllDims.{u} :=
  localUniformization_all_of_inputs (gradedFreeTangentModule_of_remainingInputs H) (residueAlgebroidExists_of_lemmas lieAlgebroidFrameDecomposition derivationOrder_and_boundaryBracket flatConnection_holds connection_galoisEquivariant_holds (commutingSemisimpleAction_of_remainingInputs H))
    (nonContinuousCase_of_choiceExists (frameAndHomogeneousBasesExist_of_gradedFreeTangentModule (gradedFreeTangentModule_of_remainingInputs H)) existsUniformUnitChartOfTangent) flatConnection_holds connection_galoisEquivariant_holds
    (fun _ _ _ _ _ _ K F => Splitting.exists_rational_degreeZero_phiLtTau K F) (continuousCase_of_chartAfterReparam flatConnection_holds (existsUnitChartOfCyclicBlockCompletion_of_remainingInputs H)) (terminalCase_of_remainingInputs H) (isFreeStronglyGoodAt_towerChart_of_remainingInputs H)
    rLn_completeAlgClosed_of_denseAmbient

theorem relativeUniformization_of_remainingInputs : RelativeUniformization.{u} := strongVGAtCentre_all_of_localUniformization (rationalChartsExistAllDims_of_remainingInputs H)

end Foliation.AllRanks.Local.Assembly
