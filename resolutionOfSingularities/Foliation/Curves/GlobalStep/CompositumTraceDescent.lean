import Mathlib

namespace Foliation.Curves.GlobalStep

universe u

theorem exists_finiteDimensional_compositum (K L L₁ : Type u) [Field K] [Field L] [Field L₁] [Algebra K L] [Algebra K L₁]
    [FiniteDimensional K L₁] :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra L F) (_ : FiniteDimensional L F) (ι₁ : L₁ →+* F),
      ∀ a : K, ι₁ (algebraMap K L₁ a) = algebraMap L F (algebraMap K L a) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct K L L₁)
  let _ : Field (TensorProduct K L L₁ ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite L (TensorProduct K L L₁) := Module.Finite.base_change K L L₁
  have hfin : Module.Finite L (TensorProduct K L L₁ ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L M).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨TensorProduct K L L₁ ⧸ M, inferInstance, inferInstance, hfin,
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight : L₁ →ₐ[K] TensorProduct K L L₁).toRingHom, ?_⟩
  intro a
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Ideal.Quotient.mk_algebraMap]
  congr 1
  rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply K L (TensorProduct K L L₁)]

theorem exists_isIntegral_finrank_mul_eq_sum_of_map {O L F : Type u} [CommRing O] [Field L] [Field F] [CharZero L] [Algebra O L] [Algebra L F]
    [Algebra O F] [IsScalarTower O L F] [FiniteDimensional L F] {ι : Type*} [Fintype ι] (y : ι → L) (x : L)
    (c : ι → F) (hc : ∀ i, IsIntegral O (c i)) (hx : ∑ i, c i * algebraMap L F (y i) = algebraMap L F x) :
    ∃ z : ι → L, (∀ i, IsIntegral O (z i)) ∧ (Module.finrank L F : L) * x = ∑ i, z i * y i := by
  refine ⟨fun i => Algebra.trace L F (c i), fun i => Algebra.isIntegral_trace (hc i), ?_⟩
  have h := congrArg (Algebra.trace L F) hx
  rw [Algebra.trace_algebraMap, map_sum] at h
  rw [← nsmul_eq_mul, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (c i), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

end Foliation.Curves.GlobalStep
