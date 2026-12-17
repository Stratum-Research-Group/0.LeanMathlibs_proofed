import Foliation.Curves.LocalToGlobal.IntersectionWithSubfieldLocalisation
import Foliation.Algebra.IntegralClosureFinite

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem isNoetherianRing_inf_subfield [CharZero k] (St : Subalgebra k E) (K : IntermediateField k E) (Kp : IntermediateField K E)
    [FiniteDimensional K Kp] [IsNoetherianRing ↥(St ⊓ K.toSubalgebra)] [IsIntegrallyClosed ↥(St ⊓ K.toSubalgebra)]
    (hR1frac : ∀ x ∈ K, ∃ a ∈ (St ⊓ K.toSubalgebra : Subalgebra k E), ∃ b ∈ (St ⊓ K.toSubalgebra : Subalgebra k E),
      b ≠ 0 ∧ x = a / b)
    (hCS : ∀ x ∈ Kp, IsIntegral ↥(St ⊓ K.toSubalgebra) x → x ∈ St)
    (hloc : ∀ z ∈ St, z ∈ Kp → ∃ a b : E, a ∈ Kp ∧ IsIntegral ↥(St ⊓ K.toSubalgebra) a ∧ b ∈ Kp ∧
      IsIntegral ↥(St ⊓ K.toSubalgebra) b ∧ b ≠ 0 ∧ b⁻¹ ∈ St ∧ z = a / b) :
    IsNoetherianRing ↥(St ⊓ (Kp.restrictScalars k).toSubalgebra) := by
  classical
  set R1 := St ⊓ K.toSubalgebra
  letI : Algebra R1 K := (Subalgebra.inclusion (inf_le_right : R1 ≤ K.toSubalgebra)).toRingHom.toAlgebra
  haveI : IsScalarTower R1 K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFractionRing R1 K := isFractionRing_of_le_intermediateField R1 K inf_le_right hR1frac
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI hfin := Algebra.integralClosureFiniteCharZero R1 K E Kp
  set C' := Algebra.integralClosureIn R1 Kp
  letI : CommRing C' := C'.toCommRing
  letI : Algebra R1 C' := C'.algebra
  have hNoeth : IsNoetherian R1 C' := isNoetherian_of_isNoetherianRing_of_finite R1 C'
  haveI : IsNoetherianRing C' := isNoetherian_of_tower (S := C') (M := C') R1 hNoeth
  set Sp := St ⊓ (Kp.restrictScalars k).toSubalgebra
  have hmemC : ∀ x, x ∈ C' ↔ IsIntegral R1 x ∧ x ∈ Kp := fun x => Algebra.mem_integralClosureIn
  have hCSp : ∀ x : C', (x : E) ∈ Sp := fun x =>
    ⟨hCS _ ((hmemC _).1 x.2).2 ((hmemC _).1 x.2).1, ((hmemC _).1 x.2).2⟩
  let f : C' →+* Sp :=
    { toFun := fun x => ⟨x, hCSp x⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra C' Sp := f.toAlgebra
  let Mo : Submonoid C' :=
    { carrier := {c | ((c : E)⁻¹) ∈ St ∧ (c : E) ≠ 0}
      mul_mem' := fun {a b} ha hb => ⟨by
          show ((a : E) * b)⁻¹ ∈ St
          rw [mul_inv]; exact St.mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨by show (1 : E)⁻¹ ∈ St; rw [inv_one]; exact St.one_mem, one_ne_zero⟩ }
  haveI : IsLocalization Mo Sp := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨c, hci, hc0⟩
      refine ⟨⟨f c, ⟨(c : E)⁻¹, hci, (show (c : E)⁻¹ ∈ Kp from inv_mem ((hmemC _).1 c.2).2)⟩,
        Subtype.ext (mul_inv_cancel₀ hc0), Subtype.ext (inv_mul_cancel₀ hc0)⟩, rfl⟩
    · intro z
      obtain ⟨a, b, haK, ha, hbK, hb, hb0, hbi, e⟩ := hloc z z.2.1 z.2.2
      refine ⟨(⟨a, (hmemC a).2 ⟨ha, haK⟩⟩, ⟨⟨b, (hmemC b).2 ⟨hb, hbK⟩⟩, hbi, hb0⟩), ?_⟩
      apply Subtype.ext
      show (z : E) * b = a
      rw [e]; field_simp
    · intro x y h
      refine ⟨1, ?_⟩
      have h' := congrArg Subtype.val h
      have : (x : E) = y := h'
      rw [Subtype.ext this]
  exact IsLocalization.isNoetherianRing Mo Sp inferInstance

end Foliation.Curves.LocalToGlobal
