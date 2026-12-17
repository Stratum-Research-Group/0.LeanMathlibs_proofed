import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ToricStrata
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.UnitIdealBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_one (R : Subalgebra vk.integer K) : span R {(1:K)} = (R : Set K) := by
  ext x
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem isCoherentIdealSheaf_oneIdeal (W : ModelSpace vk K) : IsCoherentIdealSheaf W (oneIdeal : IdealSheaf vk K) := by
  intro A _ _
  refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, fun R _ => (span_one R).symm⟩
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact A.one_mem

def monomialLatticeOf (π : IdealSheaf vk K) (S : Set (Subalgebra vk.integer K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_monomialLatticeOf (V : ModelSpace vk K) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    monomialLattice V π R = monomialLatticeOf π (componentsThrough V π R) (monomials π R) := rfl

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.UnitIdealBlowups
