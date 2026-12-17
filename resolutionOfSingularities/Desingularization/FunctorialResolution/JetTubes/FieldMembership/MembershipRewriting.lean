import Mathlib
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
namespace Desingularization.FunctorialResolution.JetTubes.FieldMembership

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_of_eq_mem {R : Subalgebra k L} {x y : L} (e : x = y) (h : y ∈ R) : x ∈ R := by
  subst e
  exact h

theorem inv_mul_mul_eq (l d s : L) : (l * d * s)⁻¹ = (d * l)⁻¹ * s⁻¹ := by
  rw [mul_comm d l, mul_inv]

end Desingularization.FunctorialResolution.JetTubes.FieldMembership
