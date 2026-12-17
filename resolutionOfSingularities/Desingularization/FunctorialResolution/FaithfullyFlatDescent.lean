import Desingularization.FunctorialResolution.Ingredients.FlatDescentAndRegularity
import Desingularization.StatementDefinitionsSupplement
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution

theorem ideal_faithfully_flat_descent : Desingularization.FunctorialResolution.Ingredients.FaithfullyFlatIdealDescent := by
  intro A B _ _ _ _ b hb
  set a : Ideal A := b.comap (algebraMap A B) with ha
  refine le_antisymm Ideal.map_comap_le ?_
  intro x hx
  
  let f : (A ⧸ a) →ₐ[A] (B ⧸ b) := Ideal.quotientMapₐ b (Algebra.ofId A B) le_rfl
  have hf : Function.Injective f := Ideal.quotientMap_injective
  have hinj : Function.Injective (f.toLinearMap.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  
  have hker : Algebra.TensorProduct.includeLeft (S := A) (A := B) (B := B) x ∈
      RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A B) (Ideal.Quotient.mkₐ A b)) := by
    have hk : RingHom.ker (Ideal.Quotient.mkₐ A b) = b := by
      ext y
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [Algebra.TensorProduct.lTensor_ker _ (Ideal.Quotient.mkₐ_surjective A b), hk, ← hb]
    exact Ideal.mem_map_of_mem _ hx
  have h1 : (x ⊗ₜ[A] (1 : A ⧸ a) : B ⊗[A] (A ⧸ a)) = 0 := by
    apply hinj
    rw [map_zero, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one]
    simpa using hker
  have h2 : Ideal.Quotient.mk (a.map (algebraMap A B)) x = 0 := by
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B a).injective
    rw [map_zero]
    exact h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

end Desingularization.FunctorialResolution
