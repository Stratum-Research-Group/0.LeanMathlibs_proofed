import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomialValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

def denominatorIdeal {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] (B : Subalgebra k K') (x : K') : Ideal B where
  carrier := {a | (a : K') * x ∈ B}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *; rw [add_mul]; exact B.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *; rw [mul_assoc]; exact B.mul_mem c.2 ha

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
