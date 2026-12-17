import Desingularization.LogResolution.UniformizationStates.DistanceToBaseField
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N)

theorem exists_eq_aeval_div_aeval_ne_zero (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (n : N) :
    ∃ P Q : C[X], aeval a Q ≠ 0 ∧ n = aeval a P / aeval a Q := by
  obtain ⟨P, Q, h⟩ := hN n
  by_cases hQ : aeval a Q = 0
  · exact ⟨0, 1, by simp, by rw [h, hQ, div_zero]; simp⟩
  · exact ⟨P, Q, hQ, h⟩

theorem exists_mul_evalAtTmulOne_eq_evalAtTmulOne (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q) (z : N ⊗[C] N') :
    ∃ Q : C[X], aeval a Q ≠ 0 ∧ ∃ f : N'[X],
      z * evalAtTmulOne (C := C) (N' := N') a (Q.map (algebraMap C N')) = evalAtTmulOne a f := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨1, by simp, 0, by simp⟩
  | tmul n b =>
    obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval_ne_zero a hN n
    refine ⟨Q, hQ, P.map (algebraMap C N') * Polynomial.C b, ?_⟩
    rw [map_mul, evalAtTmulOne_map, evalAtTmulOne_map, evalAtTmulOne_C, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, div_mul_cancel₀ _ hQ]
    simp
  | add z w hz hw =>
    obtain ⟨Q₁, h₁, f₁, e₁⟩ := hz
    obtain ⟨Q₂, h₂, f₂, e₂⟩ := hw
    refine ⟨Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero h₁ h₂,
      f₁ * Q₂.map (algebraMap C N') + f₂ * Q₁.map (algebraMap C N'), ?_⟩
    rw [Polynomial.map_mul, map_mul, map_add, map_mul, map_mul, ← e₁, ← e₂]
    ring

theorem evalAtTmulOne_injective (ha : Transcendental C a) :
    Function.Injective (evalAtTmulOne (C := C) (N' := N') a) := by
  let e1 := polyEquivTensor C N'
  let L := LinearMap.lTensor N' (aeval (R := C) a).toLinearMap
  let cm := Algebra.TensorProduct.comm C N' N
  have hL : Function.Injective L :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (transcendental_iff_injective.mp ha)
  let M := Algebra.TensorProduct.map (AlgHom.id C N') (aeval (R := C) a)
  have hML : ∀ w, M w = L w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b q => simp [M, L]
    | add w w' h h' => rw [map_add, map_add, h, h']
  have hM : Function.Injective M := fun w w' h => hL (by rw [← hML, ← hML, h])
  have key : ∀ f : N'[X], evalAtTmulOne (C := C) (N' := N') a f = cm (M (e1 f)) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, evalAtTmulOne_C, evalAtTmulOne_X, map_mul, map_pow, map_mul,
        map_pow]
      simp [e1, M, cm, Algebra.TensorProduct.tmul_pow]
  intro f g h
  rw [key, key] at h
  exact e1.injective (hM (cm.injective h))

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness
