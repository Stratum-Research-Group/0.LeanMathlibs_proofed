import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.NaturalAtlas
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.UniqueDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.WellFormedAtlas
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.PrimeAdjunctionLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.Functoriality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FibreChartRings.FibreChartsAndDescentGradings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.FiniteGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.ChartGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralJacobianCharts.StrictRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.PrimeLocalizationEquiv
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.MonomialLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.RegularCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsomorphismInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.DifferencesOfEvaluations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Uniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.ConeLocalResolution
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.DivisorsOfPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.BaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.SpreadingGoodness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Strata
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.ToroidalRuleGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.BarycentricAtlasesAndConeResolution
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ConeSubdivision.exists_cone_resolution : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RationalConeResolution.cone_local_resolution

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricGluing.exists_natural_barycentric_atlas : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.ExistsNaturalBarycentricAtlas.{u} := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.exists_natural_barycentric_atlas

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.ChartImage.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartImage.exists_prime_adjoin_localization_equiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.good_point_spreads (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalSpreads.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.toric_good_at_spreads_to_neighborhood

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.LocalizationOfChartAdjoin.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizationAtChartPrime.localization_chart_exists

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.MonomialLift.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartLift.monomial_lift_of_chart_monoid <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.chart_monoid_description
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.chart_monoid_description p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.chart_monoid_description q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.chart_monoid_description p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.chart_monoid_description

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinToricChart.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.base_change_adjoin_toric_chart

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricStrataNormal.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.toric_strata_normal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartBlowup.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.toric_chart_blowup_of_parts <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.monoid_lift
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.adjoin_toric_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.chart_image_prime
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalChartBlowups.localization_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.regular_of_free_monoid
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.regular_of_free_monoid p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.regular_of_free_monoid q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.regular_of_free_monoid p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.regular_of_free_monoid

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.exists_regular_blowup (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleBlowupRegular.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRuleBlowup.monomial_rule_blowup_regular_of_charts <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_stalks
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_stalks p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_stalks q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_stalks p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_stalks
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.blowup_chart_toric

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictToricBoundary.strict_toric_boundary <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_as_localization
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.strata_normal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_smooth_comap (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSmoothFunctorial.{u} p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.smooth_functoriality_of_components <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ideal_of_stalks
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ideal_of_stalks p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ideal_of_stalks q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ideal_of_stalks p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialRules.ideal_of_stalks
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.rule_locally_generated
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.log_monoid_strict
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric p
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric q
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric p
    | exact fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.stalk_monoids_toric

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalCharts.BarycentricAtlasesAndConeResolution
