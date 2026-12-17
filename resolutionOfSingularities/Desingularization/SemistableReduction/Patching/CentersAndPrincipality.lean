import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.ModelCenter
import Desingularization.SemistableReduction.Patching.OpenLoci
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem centerPrincipalityOpennessProperties (L : LocalAlgebraInputs k) : CenterPrincipalityOpennessProperties k :=
  ⟨existsUnique_isModelCenter L, dominates_iff_isPrincipalAt_of_isModelCenter L, isPrincipalAt_mulIdeal_iff L, isPrincipalAt_of_dominates L, exists_monomial_generator_of_isPrincipalAt L, modelBoundsTaylorNorm_of_isPrincipalAtCenter L, isPrincipalAt_of_idealNorm_pow_mul_eq L, pullback_eq_of_idealNorm_le_of_eq L,
    pullback_subset_iff_idealNorm_le L, isOpenSubspace_and_top_mem_loci L, isOpenSubspace_inter_and_union L, isOpenSubspace_setOf_dominates L⟩

end Desingularization.SemistableReduction.Cubes
