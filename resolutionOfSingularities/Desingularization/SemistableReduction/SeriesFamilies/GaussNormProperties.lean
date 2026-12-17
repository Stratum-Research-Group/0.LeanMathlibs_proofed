import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.GaussNormSeminorm
import Desingularization.SemistableReduction.SeriesFamilies.PointExtension
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem gaussNormProperties : GaussNormProperties k :=
  ⟨GaussNorm.forall_isNonarchimedeanMulSeminorm_toFun k, GaussNorm.le_of_mem_span_or_integralClosure_forall_field k, GaussNorm.gaussNorm_bounds_forall_field k, GaussNorm.exists_gaussNorm_eq_coeff_forall_field k, GaussNorm.gaussNorm_mul_and_add_le_forall_field k,
    GaussNorm.isNonarchimedeanMulSeminorm_gaussNorm_comp_forall_field k, GaussNorm.gaussNorm_le_iff_coeffSpan_le_forall_field k, GaussNorm.gaussNorm_compExpand_forall_field k, GaussNorm.gaussNorm_eq_of_mapsToUnitMultiple_forall_field k, ZeroLocusPoints.eq_on_localization_of_eq k,
    ZeroLocusPoints.exists_point_extending k, ZeroLocusPoints.point_ext_of_eq_on k, ZeroLocusPoints.isGenericTranslate_of_gaussNorm_eq k⟩

end Desingularization.SemistableReduction.BallFamilies
