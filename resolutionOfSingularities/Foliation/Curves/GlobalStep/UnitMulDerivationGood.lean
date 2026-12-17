import Mathlib
import Foliation.Curves.GlobalStep.BadLocusStatements
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra

namespace Foliation.Curves.GlobalStep

open Statement.ProjectiveCoordinates IsLocalRing

universe u

theorem unitMulDerivationLogCanonicalIff : UnitMulDerivationLogCanonicalIff.{u} := by
  intro k K _ _ _ _ O hO θ hθ u hu0 hu hu'
  haveI := hO
  let T := derivationRestrict O θ hθ
  let U : O := ⟨u, hu⟩
  have hU : IsUnit U := (isUnit_iff_coe_ne_zero_and_inv_mem O U).mpr ⟨hu0, hu'⟩
  rw [isLogCanonicalAt_iff_notInvariantOrNonnilpotentOnCotangent O (fun a => u * θ a) (fun z => U * T z) (fun z => rfl),
    isLogCanonicalAt_iff_notInvariantOrNonnilpotentOnCotangent O θ T (fun z => rfl)]
  exact notInvariantOrNonnilpotentOnCotangent_unit_mul_iff (derivationRestrict_isAdditiveLeibniz O θ hθ) hU

end Foliation.Curves.GlobalStep
