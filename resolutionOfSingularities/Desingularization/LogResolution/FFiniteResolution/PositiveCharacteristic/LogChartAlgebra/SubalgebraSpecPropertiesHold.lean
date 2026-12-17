import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AffineChartProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

theorem subalgebraSpec_properties (k : Type u) [Field k] : SubalgebraSpecProperties k where
  spec_iff := LocalSubalgebras.mem_spec_iff
  loc_iff := LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing
  isU_iff := LocalSubalgebras.isUnitIn_iff_isUnit
  nonU_add := LocalSubalgebras.spanIn_nonUnitsIn_eq_self
  atPrime := LocalSubalgebras.exists_isPrime_eq_localizationAt_of_mem_spec
  centre := LocalSubalgebras.existsUnique_mem_spec_dominates
  self := LocalSubalgebras.mem_spec_self
  trans := LocalSubalgebras.mem_spec_trans
  mid := LocalSubalgebras.mem_spec_of_le_of_le
  top := LocalSubalgebras.top_mem_spec
  span_local := LocalSubalgebras.mem_spanIn_iff_forall_mem_spec
  mem_local := LocalSubalgebras.mem_iff_forall_mem_spec
  span_loc := LocalSubalgebras.mem_spanIn_iff_of_isLocalizationOf
  chart := LocalSubalgebras.isNoetherianRing_and_finiteType_of_isAffineChart
  pt := LocalSubalgebras.isLocalSubalgebra_and_essFiniteType_of_isPoint
  fin_span := LocalSubalgebras.exists_finite_spanIn_eq k
  val_ex := LocalSubalgebras.exists_isValuationSubalgebra_dominates k
  val := LocalSubalgebras.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra k
  normal_val := LocalSubalgebras.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := LocalSubalgebras.exists_generator_of_spanIn_eq_singleton k
  princ_factor := LocalSubalgebras.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := LocalSubalgebras.mem_localizationAway_iff k
  away_chart := LocalSubalgebras.isAffineChart_localizationAway_and_spec_eq k
  span_away := LocalSubalgebras.mem_spanIn_localizationAway_iff k
  spread := LocalSubalgebras.exists_subset_localizationAway_of_finite k
  refine := LocalSubalgebras.exists_localizationAway_eq_of_mem_spec k
  qc := LocalSubalgebras.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
