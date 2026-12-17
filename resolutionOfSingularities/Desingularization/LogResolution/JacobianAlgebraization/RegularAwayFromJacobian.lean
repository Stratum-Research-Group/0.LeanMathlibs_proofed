import Desingularization.LogResolution.JacobianAlgebraization.JacobianDeterminantDivisibility
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion

variable (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m N : ℕ}

theorem charP_polynomialRingOverPowerSeries : CharP (PolynomialRingOverPowerSeries κ m N) p :=
  charP_of_injective_algebraMap (algebraMap κ (PolynomialRingOverPowerSeries κ m N)).injective p

theorem charP_polynomialRingOverPolynomial : CharP (PolynomialRingOverPolynomial κ m N) p :=
  charP_of_injective_algebraMap (algebraMap κ (PolynomialRingOverPolynomial κ m N)).injective p

end Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion
