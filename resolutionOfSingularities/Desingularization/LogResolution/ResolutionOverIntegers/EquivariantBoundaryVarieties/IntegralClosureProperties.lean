import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherenceOfIntegralClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties
universe u

theorem integralClosureProperties_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) : IntegralClosureProperties k where
  val := mem_idealIntegralClosure_iff_forall_isValuationSubalgebra hB
  val_dom := fun hR => mem_idealIntegralClosure_iff_forall_dominates hB hR
  span := spanIn_idealIntegralClosure_and_idempotent hB
  mono := idealIntegralClosure_subset_of_subset hB
  mul := mul_mem_idealIntegralClosure_mul hB
  pow := pow_mem_idealIntegralClosure_pow_iff hB
  princ := idealIntegralClosure_singleton_of_isNormal hB
  sub := idealIntegralClosure_subset_radicalIn hB
  loc := idealIntegralClosure_eq_spanIn_of_isLocalizationOf hB
  idl := isCoherentIdeal_integralClosureIdeal hB
  norm := le_of_mem_idealIntegralClosure

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
