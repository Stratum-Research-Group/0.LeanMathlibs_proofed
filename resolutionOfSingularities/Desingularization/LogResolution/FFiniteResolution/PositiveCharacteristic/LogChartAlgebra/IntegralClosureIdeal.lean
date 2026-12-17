import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealCoherent
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties
universe u

theorem integralClosureIdeal_properties_of_spec (k : Type u) [Field k] (hB : SubalgebraSpecProperties k) : IntegralClosureProperties k where
  val := mem_integralClosureIdeal_iff_forall_valuation hB
  val_dom := fun hR => mem_integralClosureIdeal_iff_forall_dominates hB hR
  span := spanIn_integralClosureIdeal_eq_and_idem hB
  mono := integralClosureIdeal_mono hB
  mul := mul_mem_integralClosureIdeal_mul hB
  pow := pow_mem_integralClosureIdeal_pow_iff hB
  princ := integralClosureIdeal_singleton_of_isNormal hB
  sub := integralClosureIdeal_subset_radicalIn hB
  loc := integralClosureIdeal_eq_spanIn_of_isLocalizationOf hB
  idl := isCoherentIdeal_integralClosureIdeal hB
  norm := toFun_le_of_mem_integralClosureIdeal

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
