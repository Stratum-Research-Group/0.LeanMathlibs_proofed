import Foliation.Compat.Algebra.SupportedSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.HomogeneousComponents
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
namespace Foliation.Compat.Algebra
open Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra LogCharts
universe u
variable {k : Type u} [Field k] {r c d : ℕ}
theorem homogeneousComponent_smul (m : Fin r → ℤ) (a : k) (x : HomogeneousComponents.ModelRing k r c d) : HomogeneousComponents.homogeneousComponent m (a • x) = a • HomogeneousComponents.homogeneousComponent m x := by
  ext t
  simp only [HomogeneousComponents.homogeneousComponent, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  simp only [Finsupp.filter_apply, Finsupp.smul_apply]; split_ifs <;> simp
section torus
variable {k : Type u} [Field k] {r c d : ℕ}
end torus
section closed
variable {k : Type u} [Field k] {r c d : ℕ}
end closed
end Foliation.Compat.Algebra
