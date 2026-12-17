import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.RealPowerOfSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.PointLocalRing

universe u

variable (k : Type u) [CommRing k]

theorem localSeminormProperties_of_integralClosureAxioms (hIcl : IntegralClosureAxioms k) : LocalSeminormProperties k where
  loc w := LocalSeminormProperties.point_isLocalSubalgebra w
  cen_loc c := LocalSeminormProperties.isLocalSubalgebra_at_center c
  cen_ex hA h1 := LocalSeminormProperties.exists_mem_spec_isCentredAt hA h1
  cen_val w := LocalSeminormProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := LocalSeminormProperties.eq_of_isCentredAt hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := LocalSeminormProperties.exists_generator_idealNorm_eq_and_le hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := LocalSeminormProperties.idealNorm_mul_add_pow_integralClosure hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := LocalSeminormProperties.idealNorm_pullback_eq_of_liesOver hW hW' hO hJ h
  norm_res hW hVW h := LocalSeminormProperties.idealNorm_eq_of_subset_of_isNormalVariety hW hVW h
  pow w t ht := LocalSeminormProperties.exists_isRpow_isCentredAt_iff_idealNorm_eq w t ht
  ext h h' hv := LocalSeminormProperties.ext_of_mem_spec h h' hv

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
