import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u

namespace MonomialRadicals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 :=
  Units.ne_zero _

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

end MonomialRadicals

end Desingularization.LogResolution.BirationalAlgebra.LogCharts
