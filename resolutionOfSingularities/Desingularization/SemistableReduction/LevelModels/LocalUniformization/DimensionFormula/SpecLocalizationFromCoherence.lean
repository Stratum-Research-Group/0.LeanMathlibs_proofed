import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AffineChartsAndValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem specLocalizationProperties_of_isCoherentAtChartsAndPoints (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hC : LocalSubalgebras.IsCoherentAtChartsAndPoints vk) : SpecLocalizationProperties vk where
  spec_iff := LocalSubalgebras.mem_spec_iff
  loc_iff := LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing
  isU_iff := LocalSubalgebras.isUnitIn_coe_iff
  nonU_add := LocalSubalgebras.span_nonunitsIn
  atPrime := LocalSubalgebras.exists_isLocalizationAtPrime_of_mem_spec
  centre := LocalSubalgebras.existsUnique_mem_spec_dominates
  self := LocalSubalgebras.mem_spec_self
  trans := LocalSubalgebras.mem_spec_trans
  mid := LocalSubalgebras.mem_spec_of_le_of_le
  top := LocalSubalgebras.top_mem_spec
  span_local := LocalSubalgebras.mem_span_iff_forall_mem_spec
  mem_local := LocalSubalgebras.mem_iff_forall_mem_spec
  span_loc := LocalSubalgebras.mem_span_iff_of_isLocalizationOf
  chart := LocalSubalgebras.coherent_and_normal_and_finiteType_of_isAffineChart hC
  pt := LocalSubalgebras.local_normal_coherent_essFiniteType_of_isPoint hC
  fin_span := LocalSubalgebras.exists_finite_subset_span_eq_of_fg vk
  val_ex := LocalSubalgebras.exists_isValuationSubalgebra_dominates vk
  val := LocalSubalgebras.local_normal_principal_of_isValuationSubalgebra vk
  normal_val := LocalSubalgebras.isIntegral_iff_forall_isValuationSubalgebra vk
  gen_of_princ := LocalSubalgebras.exists_generator_mem_of_span_eq_singleton vk
  princ_factor := LocalSubalgebras.exists_eq_span_singleton_of_mul_eq_span_singleton vk
  mem_away := LocalSubalgebras.mem_away vk
  away_chart := LocalSubalgebras.isAffineChart_away vk
  span_away := LocalSubalgebras.mem_span_away_iff vk
  spread := LocalSubalgebras.exists_subset_away_of_finite vk
  refine := LocalSubalgebras.exists_away_eq_away vk
  qc := LocalSubalgebras.exists_finite_subset_isUnitIn_cover vk

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
