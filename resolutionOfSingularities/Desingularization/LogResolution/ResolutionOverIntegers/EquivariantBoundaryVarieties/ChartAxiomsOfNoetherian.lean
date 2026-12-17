import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem chartAxioms_of_isNoetherianRing (k : Type u) [CommRing k] [IsNoetherianRing k] : ChartAxioms k where
  spec_iff := NormalAffineChart.mem_spec_iff
  loc_iff := NormalAffineChart.isLocalSubalgebra_iff
  isU_iff := NormalAffineChart.isUnitIn_coe_iff
  nonU_add := NormalAffineChart.spanIn_nonUnitsIn_eq
  atPrime := NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec
  centre := NormalAffineChart.existsUnique_mem_spec_dominates
  self := NormalAffineChart.self_mem_spec
  trans := NormalAffineChart.mem_spec_trans
  mid := NormalAffineChart.mem_spec_of_le_of_le
  top := NormalAffineChart.top_mem_spec
  span_local := NormalAffineChart.mem_spanIn_iff_forall_mem_spec
  mem_local := NormalAffineChart.mem_iff_forall_mem_spec
  span_loc := NormalAffineChart.mem_spanIn_iff_of_isLocalizationOf
  chart := NormalAffineChart.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart
  pt := NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint
  fin_span := NormalAffineChart.exists_finite_subset_spanIn_eq k
  val_ex := NormalAffineChart.exists_isValuationSubalgebra_dominates k
  val := NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra k
  normal_val := NormalAffineChart.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := NormalAffineChart.exists_generator_mem_of_spanIn_eq_singleton k
  princ_factor := NormalAffineChart.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := NormalAffineChart.mem_away_iff k
  away_chart := NormalAffineChart.isNormalAffineChart_away k
  span_away := NormalAffineChart.mem_spanIn_away_iff k
  spread := NormalAffineChart.exists_isUnitIn_subset_away k
  refine := NormalAffineChart.exists_away_eq_away_of_mem_spec k
  qc := NormalAffineChart.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
