import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

open TensorProduct KaehlerDifferential

variable {k K K₁ : Type*} [Field k] [Field K] [Field K₁] [Algebra k K] [Algebra k K₁] [Algebra K K₁]
  [IsScalarTower k K K₁]

theorem exists_derivation_extension [Algebra.FormallyEtale K K₁] (D : Derivation k K K) :
    ∃ D₁ : Derivation k K₁ K₁, ∀ x : K, D₁ (algebraMap K K₁ x) = algebraMap K K₁ (D x) := by
  let D' : Derivation k K K₁ := (Algebra.linearMap K K₁).compDer D
  let f : Ω[K⁄k] →ₗ[K] K₁ := D'.liftKaehlerDifferential
  let g : K₁ ⊗[K] Ω[K⁄k] →ₗ[K₁] K₁ := LinearMap.liftBaseChange K₁ f
  let e := tensorKaehlerEquivOfFormallyEtale k K K₁
  refine ⟨(g ∘ₗ e.symm.toLinearMap).compDer (KaehlerDifferential.D k K₁), fun x => ?_⟩
  rw [Derivation.coe_comp]
  simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
    Function.comp_apply, Derivation.coeFn_coe]
  rw [show e.symm ((KaehlerDifferential.D k K₁) (algebraMap K K₁ x)) =
      1 ⊗ₜ KaehlerDifferential.D k K x from
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k K K₁ x]
  simp [g, f, D']

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
