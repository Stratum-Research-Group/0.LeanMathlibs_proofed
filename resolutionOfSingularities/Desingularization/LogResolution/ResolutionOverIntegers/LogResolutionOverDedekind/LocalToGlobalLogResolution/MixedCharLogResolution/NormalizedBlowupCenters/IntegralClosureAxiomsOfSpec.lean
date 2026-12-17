import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IntegralClosureCoherence
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms
universe u

theorem integralClosureAxioms_of_specAxioms (k : Type u) [CommRing k] (hB : SpecAxioms k) : IntegralClosureAxioms k where
  val := mem_idealIntegralClosure_iff_forall_valuation hB
  val_dom := fun hR => mem_idealIntegralClosure_iff_forall_dominates hB hR
  span := spanIn_idealIntegralClosure_eq_and_idempotent hB
  mono := idealIntegralClosure_subset_of_le_of_subset hB
  mul := mul_mem_idealIntegralClosure_mul hB
  pow := pow_mem_idealIntegralClosure_pow_iff hB
  princ := idealIntegralClosure_singleton_eq_spanIn_of_isNormal hB
  sub := idealIntegralClosure_subset_radicalIn_of_isNormal hB
  loc := idealIntegralClosure_eq_spanIn_of_isLocalizationOf hB
  idl := isCoherentIdeal_integralClosureIdeal_of_isCoherentIdeal hB
  norm := toFun_le_of_mem_idealIntegralClosure

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
