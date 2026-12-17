import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.LogChartAlgebra.ChartSpectrumBasics
namespace Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem subalgebraSpectrumProperties (k : Type u) [Field k] : SubalgebraSpectrumProperties k where
  spec_iff := Localizations.mem_spec_iff
  loc_iff := Localizations.isLocalSubalgebra_iff_isLocalRing
  isU_iff := Localizations.isUnitIn_coe_iff
  nonU_add := Localizations.spanIn_nonUnits_eq
  atPrime := Localizations.exists_isLocalizationAtPrime_of_mem_spec
  centre := Localizations.existsUnique_mem_spec_dominates
  self := Localizations.mem_spec_self
  trans := Localizations.mem_spec_trans
  mid := Localizations.mem_spec_of_le_of_le
  top := Localizations.top_mem_spec
  span_local := Localizations.mem_spanIn_iff_forall_mem_spec
  mem_local := Localizations.mem_iff_forall_mem_spec
  span_loc := Localizations.mem_spanIn_iff_exists_isUnitIn_mul
  chart := Localizations.isNoetherian_isNormal_finiteType_of_isChart
  pt := Localizations.isLocal_isNormal_essFiniteType_of_isPoint
  fin_span := Localizations.exists_finite_subset_spanIn_eq k
  val_ex := Localizations.exists_isValuationSubalgebra_dominates k
  val := Localizations.isLocal_isNormal_spanIn_principal_of_isValuation k
  normal_val := Localizations.isIntegral_iff_forall_isValuationSubalgebra k
  gen_of_princ := Localizations.exists_generator_mem_of_spanIn_eq_singleton k
  princ_factor := Localizations.exists_eq_span_singleton_of_mul_eq_span_singleton k
  mem_away := Localizations.mem_away_iff k
  away_chart := Localizations.isChart_away_and_spec_away_eq k
  span_away := Localizations.mem_spanIn_away_iff k
  spread := Localizations.exists_isUnitIn_subset_away k
  refine := Localizations.exists_away_eq_away_of_mem_spec k
  qc := Localizations.exists_finite_subset_covering_spec k

end Desingularization.SemistableReduction.BirationalAlgebra
