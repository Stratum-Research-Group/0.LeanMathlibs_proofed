import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialResidues
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras IsLocalRing MvPolynomial
universe u

section
variable {K : Type u} [Field K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : laurentMonomial e (n • a) = laurentMonomial e a ^ n := by
  induction n with
  | zero => simp [laurentMonomial_zero]
  | succ n ih => rw [succ_nsmul, laurentMonomial_add, ih, pow_succ]

end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.RegularMonomialCoordinates
