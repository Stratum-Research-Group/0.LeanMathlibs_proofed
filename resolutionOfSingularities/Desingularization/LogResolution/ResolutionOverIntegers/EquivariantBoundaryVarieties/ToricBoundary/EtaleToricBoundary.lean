import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ComapMaximalIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

@[instance_reducible] noncomputable def monoidAlgebraAlgebra (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (n : ℕ) (S : Type u) [CommRing S]
    [Algebra (ToricPolynomialRing k Q n) S] : Algebra (AddMonoidAlgebra k Q) S :=
  ((algebraMap (ToricPolynomialRing k Q n) S).comp MvPolynomial.C).toAlgebra

theorem monomial_eq_algebraMap_toricMonomial {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (n : ℕ) (S : Type u) [CommRing S] [Algebra (ToricPolynomialRing k Q n) S]
    (q : Q) : @monomial k _ r Q S _ (monoidAlgebraAlgebra k Q n S) q = algebraMap (ToricPolynomialRing k Q n) S (toricMonomial k Q n q) := rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
