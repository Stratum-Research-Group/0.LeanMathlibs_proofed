import Desingularization.LogResolution.AbhyankarInequality.TypeFourSeparableExtension
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.SeparableClosureField
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem isAlgClosed_of_mem_iff_isIntegral [IsAlgClosed Ω] {Np C : IntermediateField k Ω}
    (hC : ∀ a, a ∈ C ↔ IsIntegral Np a) : IsAlgClosed C := by
  have : IsAlgClosed (algebraicClosure Np Ω) := IsAlgClosure.isAlgClosed Np
  let e : algebraicClosure Np Ω ≃+* C :=
    { toFun := fun x => ⟨x.1, (hC _).2 ((mem_algebraicClosure_iff').1 x.2)⟩
      invFun := fun y => ⟨y.1, (mem_algebraicClosure_iff').2 ((hC _).1 y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsAlgClosed.of_ringEquiv _ _ e

def closureField (w : Valuation Ω ℝ≥0) (F : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {a | IsInClosure w F a}
  mul_mem' ha hb := HenselizationField.isInClosure_mul ha hb
  one_mem' := HenselizationField.isInClosure_of_mem F.one_mem
  add_mem' ha hb := HenselizationField.isInClosure_add ha hb
  zero_mem' := HenselizationField.isInClosure_of_mem F.zero_mem
  algebraMap_mem' c := HenselizationField.isInClosure_of_mem (F.algebraMap_mem c)
  inv_mem' _ ha := HenselizationField.isInClosure_inv ha

end Desingularization.LogResolution.Henselization.SeparableClosureField
