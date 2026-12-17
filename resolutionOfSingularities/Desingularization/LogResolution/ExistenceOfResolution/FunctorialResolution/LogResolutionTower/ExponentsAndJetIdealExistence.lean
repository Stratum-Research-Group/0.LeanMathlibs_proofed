import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsByMatrix
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundedInteriorJetInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ChartModelsAndCodimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.RootTorsorLiftsAndPrincipalPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CodimensionAlongMorphisms.CodimensionEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentContinuity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.ExponentFromJetPsi
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentPullback.PullbackIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.RunPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.SaturationFlatPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatDescentOfIdealEquality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullbackOfJets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantBoundOfInterior
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferOfRowReduction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiBoundOfTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.LocalRingQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LocalNormsAndImmersionAmpleness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowersAndAdmissibleConstants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormTransfer.PositivityOfFunctionNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupOfIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDensePreimage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalDifferentialIdeals.PrincipalMinorSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalkIdeals.MinorsUnderPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalStalks.PrincipalStalksAndDescentBirationality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PsiTransferCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.UpwardRegularityAndWindowDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.TubePartnersAndJetRegions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerPullback.ChartMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.HomDetermination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.TubeStagesAndPullbackComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRuns
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunsFromBallSuprema
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.GradedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentsAndJetIdealExistence
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.jet_ideals_comap (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.pullback_integral_closure_of_jet_pullback <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.exponent_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ExponentConditionComap.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exponent_pullback_integrality <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_invariants_pullback q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.admissible_smooth_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsPullbackViaJets.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunPullback_of_components <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_root_torsor_and_lift
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_root_torsor_and_lift p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_root_torsor_and_lift q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_pullback
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_pullback p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_pullback q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.krull_dim_le_of_smooth
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.krull_dim_le_of_smooth p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.krull_dim_le_of_smooth q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codimEqOfRootTorsor
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codimEqOfRootTorsor p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codimEqOfRootTorsor q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.codimEqOfRootedSetupHom
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.codimEqOfRootedSetupHom p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.codimEqOfRootedSetupHom q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.principalIdealSheafComap
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.principalIdealSheafComap p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.principalIdealSheafComap q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.comapMulIdealSheaf
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.comapMulIdealSheaf p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.comapMulIdealSheaf q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.flatLocalEqualityIff
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.flatLocalEqualityIff p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.flatLocalEqualityIff q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.windowDataRestrictsToOpens
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.windowDataRestrictsToOpens p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.windowDataRestrictsToOpens q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.saturationSheafExists
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.saturationSheafExists p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.saturationSheafExists q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.jet_ideals_comap
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.jet_ideals_comap p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.jet_ideals_comap q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.exponent_pullback
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.exponent_pullback p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.exponent_pullback q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_ideal_pair_exists_unique <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_local_norms
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_local_norms p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_local_norms q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_continuous_log_jet_norm (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LogRatioExtendsToCompactSpace.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.logRatioExtendsToCompactSpace_of_berkovichExponentModel <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_continuous_log_norm_on_compact_model
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_continuous_log_norm_on_compact_model p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_continuous_log_norm_on_compact_model q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_exists
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_exists p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_exists q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_comap_isEffectiveCartier
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_comap_isEffectiveCartier p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_comap_isEffectiveCartier q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_exponent (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsJetExponent.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_exponent_of_jetPsi_pos <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_psi_pos
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_psi_pos p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_psi_pos q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_continuous_log_jet_norm
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_continuous_log_jet_norm p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_continuous_log_jet_norm q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_admissible_up_constants (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdmissibleConstantsViaJets.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.rootedRunExists_of_existsSupOnBallsIdeal <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_regular_along_root_divisor
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_regular_along_root_divisor p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsor_regular_along_root_divisor q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimension.krull_dim_at_generic_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimension.krull_dim_at_generic_point p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimension.krull_dim_at_generic_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_exponent
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_exponent p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_exponent q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_ideals_exist_unique q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.pow_le_jet_ideals_mul
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.pow_le_jet_ideals_mul p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.pow_le_jet_ideals_mul q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentsAndJetIdealExistence
