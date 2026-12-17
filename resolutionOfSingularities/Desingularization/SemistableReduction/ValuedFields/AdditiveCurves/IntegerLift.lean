import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableImage
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

open IntermediateField

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} {H : Type u} [Field H] [Algebra k H]

def preimageLift (jH : H →+* Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.CompletionField w) (L : IntermediateField k Ω)
    (halg : ∀ a : k, jH (algebraMap k H a) = integralSubring w (algebraMap k Ω a)) : IntermediateField k H where
  carrier := {e | ∃ x ∈ L, integralSubring w x = jH e}
  mul_mem' := by
    rintro a b ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩; exact ⟨x * y, L.mul_mem hx hy, by simp [hxe, hye]⟩
  one_mem' := ⟨1, L.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩; exact ⟨x + y, L.add_mem hx hy, by simp [hxe, hye]⟩
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  algebraMap_mem' a := ⟨algebraMap k Ω a, L.algebraMap_mem a, (halg a).symm⟩
  inv_mem' := by
    rintro a ⟨x, hx, hxe⟩; exact ⟨x⁻¹, L.inv_mem hx, by rw [map_inv₀, hxe, map_inv₀]⟩

theorem exists_lift_integers (jH : H →+* Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.AmbientCompletion.CompletionField w) (L : IntermediateField k Ω)
    (halg : ∀ a : k, jH (algebraMap k H a) = integralSubring w (algebraMap k Ω a))
    (E : IntermediateField k H) (hE : E ≤ preimageLift jH L halg) (hs : ∀ y : H, IsSeparable E y) :
    ∃ jO : H →ₐ[k] Ω, ∀ y, integralSubring w (jO y) = jH y ∧ IsSeparable L (jO y) := by
  have hx : ∀ y : H, ∃ x : Ω, integralSubring w x = jH y ∧ IsSeparable L x := fun y =>
    isSeparable_image jH (integralSubring w) L E (fun e he => hE he) y (hs y)
  choose f hf1 hf2 using hx
  have hi : Function.Injective (integralSubring w) := (integralSubring w).injective
  refine ⟨{ toFun := f
            map_one' := hi (by rw [hf1]; simp)
            map_mul' := fun a b => hi (by rw [hf1, map_mul, map_mul, hf1, hf1])
            map_zero' := hi (by rw [hf1]; simp)
            map_add' := fun a b => hi (by rw [hf1, map_add, map_add, hf1, hf1])
            commutes' := fun a => hi (by rw [hf1, halg]) }, fun y => ⟨hf1 y, hf2 y⟩⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds
