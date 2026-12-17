import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ChartQuotientLift
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.EtaleToricChartMonomials
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

attribute [local instance] algebraMonoidAlgebra

instance instIsScalarTowerMonoidAlgebra (T : ToricChartWithDivisors p A Q e α β) : IsScalarTower (AddMonoidAlgebra k Q) (ToricPolynomialRing k Q T.c) T.S :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.EtaleToricChartMonomials
