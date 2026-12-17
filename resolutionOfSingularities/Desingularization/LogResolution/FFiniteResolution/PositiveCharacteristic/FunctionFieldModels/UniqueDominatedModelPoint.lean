import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ModelPointLocality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.SeparatedValuativeCriterion
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

theorem modelPointDominatedUnique (k : Type u) [Field k] : ModelPointDominatedUnique k :=
  modelPointDominatedUnique_of_eqOfValuationRingDominates k (eq_of_valuationRing_dominates k)

theorem notMemSupportOfOneMemIdeal (k : Type u) [Field k] : NotMemSupportOfOneMemIdeal k :=
  notMemSupportOfOneMemIdeal_of_eqOfValuationRingDominates k (eq_of_valuationRing_dominates k)

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
