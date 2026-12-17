import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

attribute [local instance] algebraMonoidAlgebra

theorem mem_localizationAt_of_mem {P : Ideal A} {x : K} (hx : x ∈ A) : x ∈ localizationAt A P :=
  Algebra.subset_adjoin (Or.inl hx)

instance instIsScalarTowerMonoidAlgebraPolynomial (T : ToroidalChart p A Q e α) : IsScalarTower (AddMonoidAlgebra k Q) (ToricPolynomialRing k Q T.c) T.S :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem unitMonomial_add (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  ext1 i
  rw [Pi.add_apply, zpow_add]

theorem unitMonomial_ne_zero (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial
  exact Units.ne_zero _

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
