import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
open scoped TensorProduct
open KaehlerDifferential
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

section
variable (V W : Type*) [CommRing V] [CommRing W] [Algebra V W]

noncomputable def totalComplex : (V →₀ W) →ₗ[W] W ⊗[V] Ω[V⁄ℤ] :=
  Finsupp.linearCombination W (fun r : V => (1 : W) ⊗ₜ[V] D ℤ V r)

variable {V W}

@[simp] theorem total_single (r : V) (w : W) : totalComplex V W (Finsupp.single r w) = w ⊗ₜ[V] D ℤ V r := by
  simp [totalComplex, TensorProduct.smul_tmul']

end
end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
