import Foliation.AllRanks.Global.FieldCriterion.RootOfUnitFromStrictHenselization
import Foliation.AllRanks.Global.FieldCriterion.StrictHenselizationIntegralClosureLocal

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem unitRootInRefinedEtaleNbhd_of_realization (hN : StrictHenselizationElementsInEtaleNbhd K X π) : UnitRootInRefinedEtaleNbhd K X π :=
  unitRootInRefinedEtaleNbhd_of_integralClosureLocal K X π integralClosureStrictHenselizationLocal hN

end Foliation.AllRanks.Global.FieldCriterion
