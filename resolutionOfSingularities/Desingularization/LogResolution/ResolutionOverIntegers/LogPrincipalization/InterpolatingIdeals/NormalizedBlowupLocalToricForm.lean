import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BlowupChartLocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
universe u

section
variable {K : Type u} [Field K]

theorem div_eq_div_mul_div_of_eq_mul {x y ux uy ex ey : K} (hx : x = ux * ex) (hy : y = uy * ey) (huy : uy ≠ 0) (hey : ey ≠ 0) :
    x / y = (ux / uy) * (ex / ey) := by
  subst hx hy
  field_simp

theorem div_cofactors_eq_mul_div_mul_div {x y ux uy ex ey j : K} (hx : x = ux * ex) (hy : y = uy * ey) (hux : ux ≠ 0) (huy : uy ≠ 0)
    (hey : ey ≠ 0) (hj : j ≠ 0) (hy0 : y ≠ 0) : ex / ey = (x / j) * (j / y) * (uy / ux) := by
  subst hx hy
  field_simp

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
