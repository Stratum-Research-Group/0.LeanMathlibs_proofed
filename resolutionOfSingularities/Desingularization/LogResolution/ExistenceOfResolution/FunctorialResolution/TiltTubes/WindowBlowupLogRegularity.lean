import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.RootTorsorLiftsAndPrincipalPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.TubeNormalForms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.GradedDictionary
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.TranscendentalSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.WeightedIdealProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TransferToModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallsTubesAndWindowUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LocalNormsAndImmersionAmpleness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.NormalActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.PrincipalStalksAndDescentBirationality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.PrincipalPowerStalk
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterNonvanishing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.DomainStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.InjectivityOffUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RelativeAmpleness.AmpleDescentAndCoactionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.RootedSetupPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.TorusActionNormality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.ChartModelExistenceAndBaseMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.TubePartnersAndJetRegions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.MultiplicativeActionsAndCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.Criterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionTorsors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.TubeStagesAndPullbackComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.LocalNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowBlowupRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.PrincipalOfValuative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.WindowBlowupLogRegularity
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FibreCharts.exists_torus_set_embedding (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.GradedChartToroidal.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartRingEmbeddings.exists_graded_ring_transcendental_setup

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.jet_ideal_norms_invariant (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CentreIdealNormsAgreeUnderAction.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackOfRootedSetup.torus_action_normality

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularCoordinates.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.tube_normal_crossings_of_comparison_ring_of_transfer <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.jet_ideals_homogeneous (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.homogeneity_of_normal_action <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.jet_ideal_norms_invariant
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.jet_ideal_norms_invariant p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.jet_ideal_norms_invariant q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.integrallyClosedIdealEqOfUntiltNormEq
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.integrallyClosedIdealEqOfUntiltNormEq p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.integrallyClosedIdealEqOfUntiltNormEq q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.projection_action_smooth
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.projection_action_smooth p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.projection_action_smooth q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.log_regular_projection_comap
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.log_regular_projection_comap p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupAction.log_regular_projection_comap q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube' (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.tubesTransferRegularParameters_of <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tube_normal_form_of_chart_model q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.principal_power_stalk (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BoundaryPrincipalAtStalks.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.principal_power_stalk_of_norm_hypotheses <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube'
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube' p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube' q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.specializes_iff_of_tube_relation
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.specializes_iff_of_tube_relation p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.specializes_iff_of_tube_relation q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.isLUB_norm_comap
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.isLUB_norm_comap p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.isLUB_norm_comap q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.ideal_norm_eq_sSup_spec
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.ideal_norm_eq_sSup_spec p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.ideal_norm_eq_sSup_spec q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.norm_stalk_point_of_unit_off_support
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.norm_stalk_point_of_unit_off_support p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.norm_stalk_point_of_unit_off_support q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.exists_homogeneous_coaction_jet_space (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionTransfersToModel.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_transfers_of_restrict_stable_homogeneous <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_restrict_open
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_restrict_open p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_restrict_open q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_charts_in_image
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_charts_in_image p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.coaction_charts_in_image q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.jet_ideals_homogeneous
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.jet_ideals_homogeneous p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Coactions.jet_ideals_homogeneous q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_on_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnCharts.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.boundaryPrincipalOnCharts_of <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.principal_power_stalk
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.principal_power_stalk p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.principal_power_stalk q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_principal_power_nbhd
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_principal_power_nbhd p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_principal_power_nbhd q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_valuation (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnTubes.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.boundaryPrincipalOnTubes_of <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_on_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_on_chart p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_on_chart q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPrincipalPowers.window_ideal_power_principal_valuation (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupValuativePrincipal.WindowIdealPowerValuativelyPrincipal.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.windowIdealPowerValuativelyPrincipal_of <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_valuation
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_valuation p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principal_power_valuation q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_blowup_log_regular (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBlowupIsColouredRegular.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.window_blowup_isColouredRegular <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.regular_stalk_normal_form_of_tube q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_amalgamation_of_perfect_valuations
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_amalgamation_of_perfect_valuations p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_amalgamation_of_perfect_valuations q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.tube_relation_of_valuation_extension
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.tube_relation_of_valuation_extension p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.tube_relation_of_valuation_extension q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_blowup_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_blowup_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_blowup_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_at_of_blowup_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principalization_stage_noetherian_closed_colours
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principalization_stage_noetherian_closed_colours p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.principalization_stage_noetherian_closed_colours q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_tilt_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_tilt_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_tube_partner_of_tilt_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPrincipalPowers.window_ideal_power_principal_valuation
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPrincipalPowers.window_ideal_power_principal_valuation p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowPrincipalPowers.window_ideal_power_principal_valuation q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.WindowBlowupLogRegularity
