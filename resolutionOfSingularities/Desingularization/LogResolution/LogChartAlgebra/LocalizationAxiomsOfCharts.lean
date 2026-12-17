import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.LogChartAlgebra.AffineChartBasics
namespace Desingularization.LogResolution.BirationalAlgebra
universe u

theorem localizationAxioms (k : Type u) [Field k] : LocalizationAxioms k where
  spec_iff := LocalSubrings.mem_spec_iff
  loc_iff := LocalSubrings.isLocalSubring_iff_isLocalRing
  isU_iff := LocalSubrings.isUnitIn_coe_iff
  nonU_add := LocalSubrings.spanIn_nonUnits
  atPrime := LocalSubrings.exists_isPrime_eq_localizationAt
  centre := LocalSubrings.existsUnique_mem_spec_dominates
  self := LocalSubrings.mem_spec_self
  trans := LocalSubrings.mem_spec_trans
  mid := LocalSubrings.mem_spec_of_le_of_le
  top := LocalSubrings.top_mem_spec
  span_local := LocalSubrings.mem_spanIn_iff_forall_mem_spec
  mem_local := LocalSubrings.mem_iff_forall_mem_spec
  span_loc := LocalSubrings.mem_spanIn_iff_of_isLocalizationOf
  chart := LocalSubrings.isNoetherianRing_and_isIntegrallyClosed_of_isAffineChart
  pt := LocalSubrings.isLocalSubring_and_essFiniteType_of_isPoint
  fin_span := LocalSubrings.exists_finite_subset_spanIn_eq k
  val_ex := LocalSubrings.exists_isValuationSubalgebra_dominates k
  val := LocalSubrings.isLocalSubring_isNormal_of_isValuationSubalgebra k
  normal_val := LocalSubrings.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := LocalSubrings.exists_generator_mem_of_spanIn_eq_singleton k
  princ_factor := LocalSubrings.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := LocalSubrings.mem_away_iff k
  away_chart := LocalSubrings.isAffineChart_away_and_spec_away k
  span_away := LocalSubrings.mem_spanIn_away_iff k
  spread := LocalSubrings.exists_isUnitIn_subset_away k
  refine := LocalSubrings.exists_away_eq_away k
  qc := LocalSubrings.exists_finite_subcover_isUnitIn k

end Desingularization.LogResolution.BirationalAlgebra
