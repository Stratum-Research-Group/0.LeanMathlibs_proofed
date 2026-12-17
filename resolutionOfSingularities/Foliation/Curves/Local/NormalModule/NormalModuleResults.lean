import Foliation.Curves.Local.NormalModule.CyclicVectorOverCompletion
import Foliation.Curves.Local.NormalModule.ResidueCompanionMatrix

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem normalSubmodule_finrank_eq_and_restrictToRelative_bijective (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) : S.AnnihilatorFinrankRestrictBijective := fun hstd hD =>
  S.normalSubmodule_finrank_eq_and_restrictToRelative_bijective_of_partialDenseExists hC15 hB (S.partialDenseExists_of_isStandard hstd hB) hstd hD

end DenseBlockData

end Foliation.Curves.Local.NormalModule
