import LargeCharacteristic.Mixed.LogDescent.GenericLogBaseChange

noncomputable section

universe u

open scoped TensorProduct

namespace LargeCharacteristic.Mixed

theorem genericLogInv1ConeKer_map_eq {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [Algebra D₁ D₂]
    [Module.Flat D₁ D₂] {s m a : ℕ} (x : Fin m → D₁) (Y : Fin a → D₁) (e : Fin s → D₁) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) :
    logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
        (fun j => algebraMap D₁ D₂ (e j)) N nY nE =
      (logConeKer x Y e N nY nE).map (algebraMap D₁ D₂) := by
  obtain ⟨Φ, -, -⟩ := logGr_baseChange (D₂ := D₂) x Y e N nY nE
  let κ : (D₁ ⧸ logConeKer x Y e N nY nE) →ₐ[D₁] logGr x Y e N nY nE :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId D₁ (logGr x Y e N nY nE)) (fun c hc => hc)
  have hκ : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have hflat : Function.Injective (LinearMap.lTensor D₂ κ.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap κ.toLinearMap hκ
  ext d
  have key : LinearMap.lTensor D₂ κ.toLinearMap (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D₂
      (logConeKer x Y e N nY nE) (Ideal.Quotient.mk _ d)) =
      Φ.symm (algebraMap D₂ _ d) := by
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
      map_one, Φ.symm.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  refine (RingHom.mem_ker).trans ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D₂
      (logConeKer x Y e N nY nE)).injective,
    ← map_eq_zero_iff _ hflat, key, map_eq_zero_iff _ Φ.symm.injective]

end LargeCharacteristic.Mixed

end
