import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.DualNumber
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.DualNumberDerivations

structure IsDerivation {A κ : Type*} [CommRing A] [CommRing κ] (ρ : A →+* κ) (D : A → κ) : Prop where
  add : ∀ a b, D (a + b) = D a + D b
  mul : ∀ a b, D (a * b) = ρ a * D b + ρ b * D a

namespace IsDerivation
variable {A κ : Type*} [CommRing A] [CommRing κ] {ρ : A →+* κ} {D : A → κ}

theorem map_zero (h : IsDerivation ρ D) : D 0 = 0 := by
  have := h.add 0 0; rw [add_zero] at this; linear_combination -this

theorem map_one (h : IsDerivation ρ D) : D 1 = 0 := by
  have := h.mul 1 1; rw [mul_one, _root_.map_one] at this; linear_combination -this

end IsDerivation
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.DualNumberDerivations

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.DualNumberDerivations
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.DualNumberDerivations.IsDerivation

section
variable {A κ : Type*} [CommRing A] [CommRing κ] {ρ : A →+* κ} {D : A → κ}

noncomputable def toDualNumberRingHom (h : IsDerivation ρ D) : A →+* DualNumber κ where
  toFun a := TrivSqZeroExt.inl (ρ a) + TrivSqZeroExt.inr (D a)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [h.map_one])
  map_mul' a b := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul])
    (by rw [DualNumber.snd_mul]; simp [h.mul]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp [h.map_zero])
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp [h.add])

@[simp] theorem toDualNumberRingHom_fst (h : IsDerivation ρ D) (a : A) : (toDualNumberRingHom h a).fst = ρ a := by simp [toDualNumberRingHom]
@[simp] theorem toDualNumberRingHom_snd (h : IsDerivation ρ D) (a : A) : (toDualNumberRingHom h a).snd = D a := by simp [toDualNumberRingHom]

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.DualNumberDerivations
