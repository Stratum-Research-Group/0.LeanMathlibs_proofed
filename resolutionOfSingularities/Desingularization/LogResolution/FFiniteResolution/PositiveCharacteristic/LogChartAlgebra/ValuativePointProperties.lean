import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointPower
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem valuativePointProperties_of_integralClosureProperties (hIcl : IntegralClosureProperties k) : ValuativePointProperties k where
  loc w := ValuativePointProperties.isLocalSubalgebra_support w
  cen_loc c := ValuativePointProperties.isLocalSubalgebra_of_hasCenter c
  cen_ex hA h1 := ValuativePointProperties.exists_mem_spec_hasCenter hA h1
  cen_val w := ValuativePointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuativePointProperties.eq_of_hasCenter_of_mem hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuativePointProperties.exists_mem_gens_idealNorm_eq_toFun_and_le hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := ValuativePointProperties.idealNorm_mul_add_pow_integralClosure hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuativePointProperties.idealNorm_pullback_eq_of_liesOver hW hW' hO hJ h
  norm_res hW hVW h := ValuativePointProperties.idealNorm_of_subset hW hVW h
  pow w t ht := ValuativePointProperties.exists_isRpow_idealNorm_eq_rpow w t ht
  ext h h' hv := ValuativePointProperties.ext_of_mem_spec h h' hv

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
