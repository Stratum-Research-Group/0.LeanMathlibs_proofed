import Foliation.Compat.Algebra.IdealSheafAndBlowupProperties
import Foliation.Compat.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
open Desingularization.LogRegularModels Torification Patching Algebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem one_mem_of_isUnitIn_mem {R : Subalgebra k K} {I : Set K} (hs : spanIn R I = I) {f : K} (hf : f ∈ I) (u : IsUnitIn R f) :
    (1 : K) ∈ I := by
  obtain ⟨-, hf₀, hf₁⟩ := u
  have h1 : (1 : K) = (⟨f⁻¹, hf₁⟩ : R) • f := by
    rw [Subalgebra.smul_def]
    exact (inv_mul_cancel₀ hf₀).symm
  rw [← hs, h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
variable {j : ℕ} {F : TorusInvariantPair k K j}
end Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
