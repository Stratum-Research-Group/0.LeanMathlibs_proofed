import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderLatticeIndex
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice

universe u

theorem sum_mul_intCast_sub {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a - b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) - ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem sum_mul_intCast_add {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a b : C → ℤ) :
    ∑ j, Φ ξ j * (((a + b) j : ℤ) : ℚ) = ∑ j, Φ ξ j * (a j : ℚ) + ∑ j, Φ ξ j * (b j : ℚ) := by
  simp [mul_add, Finset.sum_add_distrib]

theorem sum_mul_intCast_neg {C C' : Type u} [Fintype C] (Φ : C' → C → ℚ) (ξ : C') (a : C → ℤ) :
    ∑ j, Φ ξ j * (((-a) j : ℤ) : ℚ) = - ∑ j, Φ ξ j * (a j : ℚ) := by
  simp [Finset.sum_neg_distrib]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
