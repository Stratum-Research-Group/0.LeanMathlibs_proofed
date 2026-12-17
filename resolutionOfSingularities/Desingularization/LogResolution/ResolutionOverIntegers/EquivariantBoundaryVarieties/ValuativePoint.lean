import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RealPowerOfValuativePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointLocalization
universe u
variable (k : Type u) [CommRing k]

theorem valuativePointProperties (hIcl : IntegralClosureProperties k) : ValuativePointProperties k where
  loc w := ValuativePointProperties.isLocalSubalgebra_point w
  cen_loc c := ValuativePointProperties.isLocalSubalgebra_of_isCentredAt c
  cen_ex hA h1 := ValuativePointProperties.exists_mem_spec_isCentredAt hA h1
  cen_val w := ValuativePointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuativePointProperties.eq_of_isCentredAt hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuativePointProperties.exists_idealNorm_eq_toFun_and_le hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := ValuativePointProperties.idealNorm_mul_add_pow_and_bounds hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuativePointProperties.idealNorm_pullback hW hW' hO hJ h
  norm_res hW hVW h := ValuativePointProperties.idealNorm_of_subset hW hVW h
  pow w t ht := ValuativePointProperties.exists_isRpow_idealNorm_rpow w t ht
  ext h h' hv := ValuativePointProperties.ext_of_toFun_eq_on h h' hv

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
