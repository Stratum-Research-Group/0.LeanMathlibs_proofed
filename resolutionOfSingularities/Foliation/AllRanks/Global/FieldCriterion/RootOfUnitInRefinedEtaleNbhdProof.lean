import Foliation.AllRanks.Global.FieldCriterion.RootOfUnitFromEtaleNbhdRealization
import Foliation.AllRanks.Global.FieldCriterion.StrictHenselizationRealization

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

theorem unitRootInRefinedEtaleNbhd : UnitRootInRefinedEtaleNbhd K X π :=
  unitRootInRefinedEtaleNbhd_of_realization K X π (exists_etaleNbhd_containing_strictHenselElements K X π)

end Foliation.AllRanks.Global.FieldCriterion
