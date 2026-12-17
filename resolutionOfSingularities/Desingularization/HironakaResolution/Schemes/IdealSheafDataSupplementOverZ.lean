import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Mathlib
namespace Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementOverZ
universe u

open CategoryTheory AlgebraicGeometry Opposite

section
open AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.mul_le_right {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_left

end

section
open AlgebraicGeometry.Scheme.Hom

end

section

end

section
open AlgebraicGeometry.Scheme.IdealSheafData

end

end Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementOverZ
