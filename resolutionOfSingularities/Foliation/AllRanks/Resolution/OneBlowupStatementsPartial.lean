import Foliation.AllRanks.Resolution.ExtendDerivationToKummerChart
import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum
import Foliation.AllRanks.Resolution.BlowupChartIndependence
import Foliation.AllRanks.Resolution.InvariantDropsOnChart
import Foliation.AllRanks.Resolution.ChartOverLowerInvariant
import Foliation.AllRanks.Resolution.StabilizerOnBlowupChart
import Foliation.AllRanks.Resolution.ChartHypBaseChange
import Foliation.AllRanks.Resolution.WeightScalingDatum
import Foliation.AllRanks.Resolution.ExponentScaling
import Foliation.AllRanks.Resolution.KummerCover
import Foliation.AllRanks.Resolution.NearPrimeToBasicOpen

universe u

namespace Foliation.AllRanks.Resolution

theorem oneBlowup_statements_partial :
    AnyUniverse.FieldsExtendUniquelyToChart.{u} ∧ AnyUniverse.BlowupChartIsDatum.{u} ∧ AnyUniverse.BlowupChartIndependentOfChoices.{u} ∧ AnyUniverse.InvariantDropsOnBlowupChart.{u} ∧ AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} ∧ AnyUniverse.SymmetryLiftsToBlowupChart.{u} ∧ AnyUniverse.BlowupChartBaseChange.{u} ∧
    AnyUniverse.BlowupChartScaleWeight.{u} ∧ AnyUniverse.ReesComponentIntegralOverPower.{u} ∧ AdjoinUnitRootIsDatum'.{u} ∧ AnyUniverse.PointwiseNearPrimeUniform.{u} :=
  ⟨fieldsExtendUniquelyToChart, blowupChartIsDatum, m1_eq_adjoin_and_chartRing_chartFields_independent_of_contacts, invariantLexLt_inv_of_isChartDatum, chart_eq_base_near_of_invariantLexLt, mem_chartFields_and_preserves_R1_of_act_preserves_R, chartHyp_baseChange, chart_scaleWeight_isBaseChange, integral_Jr_mul_over_Jr_pow, kummerCover_extension_unique_and_isLieDatum,
    exists_basicOpen_of_filtrationLeAt_and_stableAt_rees⟩

end Foliation.AllRanks.Resolution
