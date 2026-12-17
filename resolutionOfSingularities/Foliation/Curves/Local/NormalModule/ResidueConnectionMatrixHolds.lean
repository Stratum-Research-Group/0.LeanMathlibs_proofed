import Foliation.Curves.Local.NormalModule.ResidueConnectionMatrix
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

theorem residueConnectionBound (S : DenseBlockData F) : S.ResidueConnectionBound := fun hstd =>
  S.residueConnectionBound_of_c1L1 (allStatements_of_std K F hstd.standard).2.2.2.2.2.2.2.2.2.2.1 hstd

end DenseBlockData

end Foliation.Curves.Local.NormalModule
