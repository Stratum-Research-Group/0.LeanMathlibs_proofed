import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ComapMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundarySupplement
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.const_natCast {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (n : ℕ) (S : Type u) [CommRing S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q n) S]
    (p : ℕ) : @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.const k _ r Q S _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q n S) (p : k) = (p : S) := by
  show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q n) S (MvPolynomial.C (AddMonoidAlgebra.single 0 (p : k))) = (p : S)
  rw [← AddMonoidAlgebra.natCast_def, map_natCast, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isScalarTower_monoidAlgebraAlgebra {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (n : ℕ) (S : Type u) [CommRing S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q n) S] :
    letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q n S; IsScalarTower (AddMonoidAlgebra k Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q n) S := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q n S
  exact IsScalarTower.of_algebraMap_eq fun x =>
    (rfl : algebraMap (AddMonoidAlgebra k Q) S x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q n) S (MvPolynomial.C x))

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundarySupplement
