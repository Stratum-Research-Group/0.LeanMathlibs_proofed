import Desingularization.WeakFactorization.MonomialMembershipCondition
import Desingularization.SemistableReduction.LogChartAlgebra.FiniteCoverOfSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_mem_of_mem_toricPoint_monoid {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D) {m : Fin C.dim → ℤ}
    (h : m ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) : AddSubmonoid (Fin C.dim → ℤ))) :
    C.monomial m ∈ R := by
  obtain ⟨p, -, hR⟩ := T.mem_spec
  rw [hR]
  have hA : C.monomial m ∈ C.adjoinMonomials
      (↑(T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))))) :=
    Algebra.subset_adjoin (Or.inr ⟨m, h, rfl⟩)
  exact Algebra.subset_adjoin (Or.inl hA)

end Desingularization.WeakFactorization
