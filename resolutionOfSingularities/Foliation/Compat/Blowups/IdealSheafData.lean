import Mathlib
import Foliation.Compat.Blowups.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {X Y : Scheme.{u}}
protected theorem mul_le_right {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I := by
  rw [le_def]
  intro U
  simp only [ideal_mul, Pi.mul_apply]
  exact Ideal.mul_le_left (I := I.ideal U) (J := J.ideal U)
protected theorem mul_le_left {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ J := by
  rw [le_def]
  intro U
  simp only [ideal_mul, Pi.mul_apply]
  exact Ideal.mul_le_right (I := I.ideal U) (J := J.ideal U)
end AlgebraicGeometry.Scheme.IdealSheafData
namespace AlgebraicGeometry.Scheme.Hom
theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  exact f.appLE_eq_app (U := ⊤)
end AlgebraicGeometry.Scheme.Hom
