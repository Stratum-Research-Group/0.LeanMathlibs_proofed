import Mathlib.FieldTheory.SeparableClosure
open IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableReductionInvariant

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def semistableReductionInvariant (κ₀ : IntermediateField k Ω) : IntermediateField k Ω :=
  (separableClosure κ₀ Ω).restrictScalars k

theorem mem_iff {κ₀ : IntermediateField k Ω} {a : Ω} : a ∈ semistableReductionInvariant κ₀ ↔ IsSeparable κ₀ a := by
  unfold semistableReductionInvariant
  rw [mem_restrictScalars, mem_separableClosure_iff]

theorem separates {κ₀ : IntermediateField k Ω} {a : Ω} (h : IsSeparable (semistableReductionInvariant κ₀) a) : a ∈ semistableReductionInvariant κ₀ := by
  have h' : IsSeparable (separableClosure κ₀ Ω) a := h
  exact mem_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable (F := κ₀) h')

theorem le_iff (κ₀ : IntermediateField k Ω) : κ₀ ≤ semistableReductionInvariant κ₀ := fun a ha =>
  mem_iff.2 (isSeparable_algebraMap (F := κ₀) (K := Ω) ⟨a, ha⟩)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableReductionInvariant
