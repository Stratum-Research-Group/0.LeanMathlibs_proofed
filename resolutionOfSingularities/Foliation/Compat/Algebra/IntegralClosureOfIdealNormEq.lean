import Foliation.Compat.Algebra.PrincipalSpanIntegralClosure
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureOfIdealNormEq
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
open Desingularization.LogRegularModels Torification Patching Algebra Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusInvariantPair k K j}
theorem dominates_trans {S R' R : Subalgebra k K} (h1 : Dominates S R') (h2 : Dominates R' R) : Dominates S R := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
end Foliation.Compat.Algebra.HasNormalizedBlowupModelProperties
