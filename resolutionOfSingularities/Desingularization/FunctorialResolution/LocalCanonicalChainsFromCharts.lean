import Desingularization.FunctorialResolution.LocalCanonicalChainsFromDimensionData
import Desingularization.FunctorialResolution.ChartsOfTowers
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.LocalDimension.LocalDimension
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.CanonicityUnderSmoothPullback
import Desingularization.FunctorialResolution.SetupOverBase.Assembly
import Desingularization.FunctorialResolution.ChartIdealPrincipal
import Desingularization.FunctorialResolution.ChainConstruction.GoodChainsFromChartRegularity
import Desingularization.FunctorialResolution.NormalizedBlowupSmoothness
import Desingularization.FunctorialResolution.ConclusionForAllSetups
import Desingularization.FunctorialResolution.JetTubes.ReducedHypotheses
import Desingularization.FunctorialResolution.JetTubes.ReducedHypothesesFromComponents
import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.Restriction
import Desingularization.FunctorialResolution.JetTubes.StableGeneratorsForAllSetups
import Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.UniqueLift
import Desingularization.FunctorialResolution.FormalTubes.NewtonLift
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.TubeChartRoofs.CommonLocalizations
import Desingularization.FunctorialResolution.JetTubes.IntegralClosuresGlue
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedPatchIsomorphism
import Desingularization.FunctorialResolution.JetTubes.NormalizedIdeals
import Desingularization.FunctorialResolution.JetTubes.InjectivityForAllSetups
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.BaseMaps
import Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAllSetups
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes

theorem localCanonicalChain_of_towerConditions_canonicalIdeal (hch : SingularIdealPrincipalOnCharts.{u}) (hSOB : TowerSetupOverBase.{u}) (hY : FullTubeOfPrincipalCharts.{u}) (hFF : ArcsLiftToCharts.{u})
    (h3a : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (hTw : TowerSetupHypotheses.{u}) (h6b : ChartChainCanonicalOfInvariantCover.{u})
    (hISj : Desingularization.FunctorialResolution.Ingredients.SingularLocusIdealSmoothStable.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_chainExistence_dimension hch hSOB hY hFF h3a
    (normalized_blowup_charts_of_tower hTw) (local_dimension_of_tower hTw) h6b hISj hY3

theorem localCanonicalChain_of_towerConditions_smoothPullback (hch : SingularIdealPrincipalOnCharts.{u}) (hSOB : TowerSetupOverBase.{u}) (hY : FullTubeOfPrincipalCharts.{u}) (hFF : ArcsLiftToCharts.{u})
    (h3a : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (hTw : TowerSetupHypotheses.{u}) (h6b : ChartChainCanonicalOfInvariantCover.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) :
    Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_towerConditions_canonicalIdeal hch hSOB hY hFF h3a hTw h6b
    singular_locus_ideal_canonical hY3

theorem localCanonicalChain_of_smoothOffBase_principalChart (hch : SingularIdealPrincipalOnCharts.{u}) (hNO : Desingularization.FunctorialResolution.SetupOverBase.TowerNormalizedBlowupSmoothOff.{u}) (hNZ : Desingularization.FunctorialResolution.SetupOverBase.TowerIdealsHaveNonZeroDivisors.{u}) (hY : FullTubeOfPrincipalCharts.{u}) (hFF : ArcsLiftToCharts.{u})
    (h3a : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (hTw : TowerSetupHypotheses.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_towerConditions_smoothPullback hch
    (SetupOverBase.setupOverBase_of_baseConditions hNO hNZ) hY hFF h3a hTw canonical_of_smooth_pullback hY3

theorem localCanonicalChain_of_smoothOffBase_valuativeSteps (hNO : Desingularization.FunctorialResolution.SetupOverBase.TowerNormalizedBlowupSmoothOff.{u}) (hNZ : Desingularization.FunctorialResolution.SetupOverBase.TowerIdealsHaveNonZeroDivisors.{u}) (hY : FullTubeOfPrincipalCharts.{u})
    (hFF : ArcsLiftToCharts.{u}) (h3a : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (hTw : TowerSetupHypotheses.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) :
    Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_smoothOffBase_principalChart chart_ideal_principal hNO hNZ hY hFF h3a hTw hY3

theorem localCanonicalChain_of_smoothOffBase_formalLocalization (hNO : Desingularization.FunctorialResolution.SetupOverBase.TowerNormalizedBlowupSmoothOff.{u}) (hNZ : Desingularization.FunctorialResolution.SetupOverBase.TowerIdealsHaveNonZeroDivisors.{u}) (hY : FullTubeOfPrincipalCharts.{u})
    (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u}) (hTw : TowerSetupHypotheses.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) :
    Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_smoothOffBase_valuativeSteps hNO hNZ hY hFF
    (ChainConstruction.exists_good_chain_of_chart_regularity hL) hTw hY3

theorem localCanonicalChain_of_tubeData_formalLocalization (hY : FullTubeOfPrincipalCharts.{u}) (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u})
    (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_smoothOffBase_formalLocalization normalized_blowup_smooth_off_singular_ideal
    exists_nonZeroDivisors_in_tower_ideals hY hFF hL good_setup_smooth_off_and_nonZeroDivisors hY3

theorem localCanonicalChain_of_tubeHypotheses (hH : Desingularization.FunctorialResolution.JetTubes.FullHypothesesForAll.{u}) (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u})
    (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_tubeData_formalLocalization (full_conclusion_forall hH hY3) hFF hL hY3

theorem localCanonicalChain_of_refinedTubeHypotheses (hH : Desingularization.FunctorialResolution.JetTubes.ReducedHypothesesForAll.{u}) (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u})
    (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_tubeHypotheses (fullHypothesesForAll_of_reduced hH) hFF hL hY3

theorem localCanonicalChain_of_ten_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hGJ : Desingularization.FunctorialResolution.JetTubes.JetGluingForAllSetups.{u}) (hSJ : Desingularization.FunctorialResolution.JetTubes.JetStabilityForAllSetups.{u})
    (hSN : Desingularization.FunctorialResolution.JetTubes.NormalizationStabilityForAllSetups.{u}) (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u})
    (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u})
    (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_refinedTubeHypotheses
    (reducedHypothesesForAll_of_components hJJ hGJ hSJ hSN hPsi hPt hCh) hFF hL hY3

theorem localCanonicalChain_of_nine_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hGJ : Desingularization.FunctorialResolution.JetTubes.JetGluingForAllSetups.{u}) (hSJ : Desingularization.FunctorialResolution.JetTubes.JetStabilityForAllSetups.{u})
    (hSN : Desingularization.FunctorialResolution.JetTubes.NormalizationStabilityForAllSetups.{u}) (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u})
    (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_ten_leaves hJJ hGJ hSJ hSN hPsi hPt hCh hFF hL
    TubeChartPoints.tube_chart_ideal_of_lift

theorem exists_unique_point_lift_newton : Desingularization.FunctorialResolution.FormalTubes.UniqueNearestFamilyArc.{u} := by
  exact unique_hahnSeries_point_lift_of_newton exists_unique_newton_lift
    fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties

theorem localCanonicalChain_of_eight_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hGJ : Desingularization.FunctorialResolution.JetTubes.JetGluingForAllSetups.{u}) (hSN : Desingularization.FunctorialResolution.JetTubes.NormalizationStabilityForAllSetups.{u})
    (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u}) (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u})
    (hL : Desingularization.FunctorialResolution.ChainConstruction.TubeChartLocalization.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_nine_leaves hJJ hGJ (stable_j_generators_all exists_unique_point_lift_newton)
    hSN hPsi hPt hCh hFF hL

theorem localCanonicalChain_of_seven_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hGJ : Desingularization.FunctorialResolution.JetTubes.JetGluingForAllSetups.{u}) (hSN : Desingularization.FunctorialResolution.JetTubes.NormalizationStabilityForAllSetups.{u})
    (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u}) (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) :
    Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_eight_leaves hJJ hGJ hSN hPsi hPt hCh hFF ProofSteps.tube_chart_localization

theorem localCanonicalChain_of_six_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hGJ : Desingularization.FunctorialResolution.JetTubes.JetGluingForAllSetups.{u}) (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u})
    (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u}) (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_seven_leaves hJJ hGJ (stable_n_generators_all exists_unique_point_lift_newton)
    hPsi hPt hCh hFF

theorem degreeZero_isomorphism : Desingularization.FunctorialResolution.JetTubes.IntegralClosureIsoForAll.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S
  exact JetSetup.normalizedPatch_iso S

theorem localCanonicalChain_of_five_leaves (hJJ : Desingularization.FunctorialResolution.JetTubes.JetCompatibilityForAllSetups.{u}) (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u})
    (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_six_leaves hJJ (integral_closures_glue_all degreeZero_isomorphism) hPsi hPt hCh hFF

theorem localCanonicalChain_of_four_leaves (hPsi : Desingularization.FunctorialResolution.JetTubes.InjectivityPropertyForAll.{u}) (hPt : Desingularization.FunctorialResolution.JetTubes.PointPropertyForAll.{u}) (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u})
    (hFF : ArcsLiftToCharts.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_five_leaves normalized_ideals_exist_all hPsi hPt hCh hFF

theorem localCanonicalChain_of_chart_formalRegularity (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) (hFF : ArcsLiftToCharts.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_four_leaves coordinate_map_injective_all_setups point_extensions_match_all_setups hCh hFF

theorem localCanonicalChain_of_chart (hCh : Desingularization.FunctorialResolution.JetTubes.ChartPropertyForAll.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact localCanonicalChain_of_chart_formalRegularity hCh regular_over_tube_charts

end Desingularization.FunctorialResolution
