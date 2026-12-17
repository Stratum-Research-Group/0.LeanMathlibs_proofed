import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u

theorem specAxioms_of_isNoetherianRing (k : Type u) [CommRing k] [IsNoetherianRing k] : SpecAxioms k where
  spec_iff := LocalSubalgebra.mem_spec_iff
  loc_iff := LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing
  isU_iff := LocalSubalgebra.isUnitIn_coe_iff_isUnit
  nonU_add := LocalSubalgebra.spanIn_nonUnitsIn_eq
  atPrime := LocalSubalgebra.exists_isPrime_eq_localizationAt_of_mem_spec
  centre := LocalSubalgebra.existsUnique_mem_spec_dominates
  self := LocalSubalgebra.mem_spec_self
  trans := LocalSubalgebra.mem_spec_trans
  mid := LocalSubalgebra.mem_spec_of_le_of_le
  top := LocalSubalgebra.top_mem_spec
  span_local := LocalSubalgebra.mem_spanIn_iff_forall_mem_spec
  mem_local := LocalSubalgebra.mem_iff_forall_mem_spec
  span_loc := LocalSubalgebra.mem_spanIn_iff_of_isLocalizationOf
  chart := LocalSubalgebra.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart
  pt := LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint
  fin_span := LocalSubalgebra.exists_finite_subset_spanIn_eq k
  val_ex := LocalSubalgebra.exists_isValuationSubalgebra_dominates k
  val := LocalSubalgebra.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra k
  normal_val := LocalSubalgebra.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := LocalSubalgebra.exists_generator_mem_of_spanIn_eq_singleton k
  princ_factor := LocalSubalgebra.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := LocalSubalgebra.mem_away_iff k
  away_chart := LocalSubalgebra.isNormalAffineChart_away_and_spec_away k
  span_away := LocalSubalgebra.mem_spanIn_away_iff k
  spread := LocalSubalgebra.exists_isUnitIn_subset_away_of_finite k
  refine := LocalSubalgebra.exists_away_eq_away_of_mem_spec k
  qc := LocalSubalgebra.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
