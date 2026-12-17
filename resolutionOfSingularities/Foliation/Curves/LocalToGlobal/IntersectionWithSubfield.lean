import Foliation.Curves.LocalToGlobal.VeryGoodCentre

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Sub
variable (St F : Subalgebra k E) (hF : ∀ x ∈ F, x ≠ 0 → x⁻¹ ∈ F)
include hF

theorem isUnit_inf_intermediateField_iff (a : ↥(St ⊓ F)) :
    IsUnit a ↔ IsUnit (Subalgebra.inclusion (inf_le_left : St ⊓ F ≤ St) a) := by
  constructor
  · intro h; exact h.map _
  · rintro ⟨⟨u, v, huv, hvu⟩, hu⟩
    have hu' : (u : E) = a := congrArg Subtype.val hu
    have h1 : (a : E) * (v : E) = 1 := by rw [← hu']; exact congrArg Subtype.val huv
    have ha0 : (a : E) ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    have hv : (v : E) = (a : E)⁻¹ := (eq_inv_of_mul_eq_one_right h1)
    refine ⟨⟨a, ⟨(a : E)⁻¹, ⟨by rw [← hv]; exact v.2, hF _ a.2.2 ha0⟩⟩,
      Subtype.ext (mul_inv_cancel₀ ha0), Subtype.ext (inv_mul_cancel₀ ha0)⟩, rfl⟩

theorem isLocalRing_inf_intermediateField [IsLocalRing St] : IsLocalRing ↥(St ⊓ F) := by
  haveI : Nontrivial ↥(St ⊓ F) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [mem_nonunits_iff, isUnit_inf_intermediateField_iff St F hF] at *
  have := IsLocalRing.nonunits_add ha hb
  rwa [← map_add] at this

theorem mem_maximalIdeal_inf_intermediateField_iff [IsLocalRing St] [IsLocalRing ↥(St ⊓ F)] (a : ↥(St ⊓ F)) :
    a ∈ maximalIdeal ↥(St ⊓ F) ↔
      Subalgebra.inclusion (inf_le_left : St ⊓ F ≤ St) a ∈ maximalIdeal St := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_inf_intermediateField_iff St F hF]

end Sub

theorem isFractionRing_of_le_intermediateField (P : Subalgebra k E) (F : IntermediateField k E) (hPF : P ≤ F.toSubalgebra)
    (hfrac : ∀ x ∈ F, ∃ a ∈ P, ∃ b ∈ P, b ≠ 0 ∧ x = a / b) :
    letI := (Subalgebra.inclusion hPF).toRingHom.toAlgebra; IsFractionRing P F := by
  letI := (Subalgebra.inclusion hPF).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    refine isUnit_iff_ne_zero.2 ?_
    intro h
    apply hy0
    exact Subtype.ext (congrArg Subtype.val h : _)
  · intro z
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfrac z z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))⟩), ?_⟩
    apply Subtype.ext
    show (z : E) * b = a
    rw [e]; field_simp
  · intro x y h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    have : (x : E) = y := h'
    rw [Subtype.ext this]

theorem isIntegrallyClosed_inf_intermediateField (St : Subalgebra k E) [IsIntegrallyClosed St] (F : IntermediateField k E)
    (hStfrac : ∀ x ∈ F, ∃ a ∈ St, ∃ b ∈ St, b ≠ 0 ∧ x = a / b)
    (hfrac : ∀ x ∈ F, ∃ a ∈ (St ⊓ F.toSubalgebra : Subalgebra k E), ∃ b ∈ (St ⊓ F.toSubalgebra : Subalgebra k E),
      b ≠ 0 ∧ x = a / b) :
    IsIntegrallyClosed ↥(St ⊓ F.toSubalgebra) := by
  letI := (Subalgebra.inclusion (inf_le_right : St ⊓ F.toSubalgebra ≤ F.toSubalgebra)).toRingHom.toAlgebra
  haveI := isFractionRing_of_le_intermediateField (St ⊓ F.toSubalgebra) F inf_le_right hfrac
  haveI : IsScalarTower ↥(St ⊓ F.toSubalgebra) F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine (isIntegrallyClosed_iff F).2 fun {x} hx => ?_

  have hxE : IsIntegral ↥(St ⊓ F.toSubalgebra) (x : E) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ↥(St ⊓ F.toSubalgebra) F E) Subtype.val_injective).2 hx
  have hxSt : (x : E) ∈ St := mem_of_isIntegral_of_isIntegrallyClosed St (hStfrac x x.2) (isIntegral_of_subalgebra_le inf_le_left hxE)
  exact ⟨⟨x, hxSt, x.2⟩, rfl⟩

end Foliation.Curves.LocalToGlobal
