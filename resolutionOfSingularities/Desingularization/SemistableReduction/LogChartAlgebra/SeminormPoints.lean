import Desingularization.SemistableReduction.LogChartAlgebra.SeminormPointPowers
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

theorem seminormPointProperties_of_integralClosureProperties (hIcl : IntegralClosureProperties k) : SeminormPointProperties k where
  loc w := SeminormPointProperties.isLocalSubalgebra_valuationRing w
  cen_loc c := SeminormPointProperties.isLocalSubalgebra_of_center c
  cen_ex hA h1 := SeminormPointProperties.exists_mem_spec_center hA h1
  cen_val w := SeminormPointProperties.exists_isValuationSubalgebra_dominates_of_center w
  cen_uniq hW hR hR' c c' := SeminormPointProperties.eq_of_hasCenter_of_isNormalVariety hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := SeminormPointProperties.idealNorm_attained_on_finite_gens hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := SeminormPointProperties.idealNorm_mulIdeal_addIdeal_powIdeal hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := SeminormPointProperties.idealNorm_pull_of_liesOver hW hW' hO hJ h
  norm_res hW hVW h := SeminormPointProperties.idealNorm_eq_of_subset hW hVW h
  pow w t ht := SeminormPointProperties.exists_isRpow_idealNorm_rpow w t ht
  ext h h' hv := SeminormPointProperties.ext_of_mem_spec_of_v_eq h h' hv

end Desingularization.SemistableReduction.BirationalAlgebra
