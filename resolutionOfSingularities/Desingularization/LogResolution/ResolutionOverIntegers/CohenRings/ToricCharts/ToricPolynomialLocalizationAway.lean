import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SplitToricFPair
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction

namespace LastVariablesLocalization
variable {r r' f : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Qb : AddSubmonoid (Fin r' → ℤ)} (k : Type*) [CommRing k] (c : ℕ)
  (e : (Fin f → ℤ) × Qb ≃+ Q)

theorem toricMonomial_add {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (a b : Q) :
    toricMonomial k Q c (a + b) = toricMonomial k Q c a * toricMonomial k Q c b := by
  simp only [toricMonomial, ← MvPolynomial.C_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem toricMonomial_zero {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : toricMonomial k Q c 0 = 1 := by
  simp only [toricMonomial, ← AddMonoidAlgebra.one_def, map_one]

theorem inrHom_apply (qb : Qb) : inrHom e qb = e (0, qb) := rfl

end LastVariablesLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
