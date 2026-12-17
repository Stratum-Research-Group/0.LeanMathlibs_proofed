import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.NormalModule.ReplaceDenseBlock
namespace Foliation.AllRanks.Local.DenseDecomposition end Foliation.AllRanks.Local.DenseDecomposition

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def _root_.Foliation.AllRanks.Local.DenseDecomposition.ChangeOfDenseCoordinatesExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S →
  ∀ M : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω, (∀ i l, M i l ∈ completionIn K) → IsUnit M.det →
  ∀ Λ : ℝ, ∃ znew : Fin S.trdeg → Ω, IsStandardDenseData (S.withDenseBlock znew) ∧
    LinearIndependent Ω (S.withDenseBlock znew).relativeDifferentialDense ∧
    Submodule.span Ω (Set.range (S.withDenseBlock znew).relativeDifferentialDense) = ⊤ ∧
    ∃ ε : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω, (∀ i q, (Λ : EReal) < addVal (ε i q)) ∧
      ∀ i, (S.withDenseBlock znew).relativeDifferentialDense i = ∑ q, (1 + ε) i q • ∑ l, M q l • S.relativeDifferentialDense l

end Foliation.AllRanks.Local.GoodLocus
