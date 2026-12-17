import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.BoundednessCriterion
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SpectralNorm
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlgClosedResidueField
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPowerSeries
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound

section
variable {Kb : Type u} [Field Kb] (Kc : Subfield Kb)

noncomputable def leftPairing {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    Kb ⊗[Kc] Kb →+* Ω :=
  letI : Algebra Kc Ω := (ι₁.comp Kc.subtype).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ ι₁ with commutes' := fun _ => rfl } : Kb →ₐ[Kc] Ω)
    ({ ι₂ with commutes' := fun c => (h c c.2).symm } : Kb →ₐ[Kc] Ω)).toRingHom

theorem pairing_tmul {Ω : Type u} [Field Ω] (ι₁ ι₂ : Kb →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a b : Kb) :
    leftPairing Kc ι₁ ι₂ h (a ⊗ₜ b) = ι₁ a * ι₂ b := rfl

theorem ringHom_ext_tensorProduct {Ω : Type u} [Field Ω] (f g : Kb ⊗[Kc] Kb →+* Ω)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) (t : Kb ⊗[Kc] Kb) : f t = g t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a b
  | add s t hs ht => rw [map_add, map_add, hs, ht]

end

section
variable {Kb : Type u} [NormedField Kb] (Kc : Subfield Kb)

theorem pairing_mem {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (ι₁ ι₂ : Kb →+* Ω)
    (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) :
    (fun t => ‖leftPairing Kc ι₁ ι₂ h t‖) ∈ specPair Kc Kb Kb := by
  refine ⟨fun a b => by simp [map_mul], fun a b => by
      beta_reduce
      rw [map_add]
      exact IsUltrametricDist.norm_add_le_max _ _,
    fun a b => by
      beta_reduce
      rw [pairing_tmul, norm_mul, h₁, h₂]⟩

theorem exists_realization (hAmb : ambientAlgebraicClosure.{u}) (x : Kb ⊗[Kc] Kb → ℝ) (hx : x ∈ specPair Kc Kb Kb) :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ι₁ ι₂ : Kb →+* Ω) (_ : ∀ x, ‖ι₁ x‖ = ‖x‖) (_ : ∀ x, ‖ι₂ x‖ = ‖x‖)
      (h : ∀ y ∈ Kc, ι₁ y = ι₂ y), ∀ t, x t = ‖leftPairing Kc ι₁ ι₂ h t‖ := by
  obtain ⟨K, iK, iKU, ψ, hψ⟩ := ClopenSpectrum.isAlgClosed_residueField x (TowerConnectedness.spectralNorm_mul hx) (TowerConnectedness.spectralNorm_add hx)
    (TowerConnectedness.spectralNorm_one hx) (TowerConnectedness.spectralNorm_zero hx) (TowerConnectedness.spectralNorm_nonneg hx)
  obtain ⟨S, iS, iSU, iSC, iSA, f, hf⟩ := hAmb K
  let g : Kb ⊗[Kc] Kb →+* S := f.comp ψ
  have hg : ∀ t, ‖g t‖ = x t := fun t => by simp [g, hf, hψ]
  let ι₁ : Kb →+* S := g.comp Algebra.TensorProduct.includeLeftRingHom
  let ι₂ : Kb →+* S := g.comp (Algebra.TensorProduct.includeRight : Kb →ₐ[Kc] Kb ⊗[Kc] Kb).toRingHom
  have h₁ : ∀ y, ‖ι₁ y‖ = ‖y‖ := fun y => by
    simp only [ι₁, RingHom.comp_apply, hg, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [TowerConnectedness.spectralNorm_tmul hx]
    simp
  have h₂ : ∀ y, ‖ι₂ y‖ = ‖y‖ := fun y => by
    simp only [ι₂, RingHom.comp_apply, hg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [TowerConnectedness.spectralNorm_tmul hx]
    simp
  have h : ∀ y ∈ Kc, ι₁ y = ι₂ y := fun y hy => by
    simp only [ι₁, ι₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    congr 1
    have e1 := Algebra.TensorProduct.algebraMap_apply (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    have e2 := Algebra.TensorProduct.algebraMap_apply' (R := Kc) (A := Kb) (B := Kb) (⟨y, hy⟩ : Kc)
    exact e1.symm.trans e2
  refine ⟨S, iS, iSU, iSC, iSA, ι₁, ι₂, h₁, h₂, h, fun t => ?_⟩
  rw [← hg t]
  congr 1
  refine ringHom_ext_tensorProduct Kc g (leftPairing Kc ι₁ ι₂ h) (fun a b => ?_) t
  rw [pairing_tmul]
  simp only [ι₁, ι₂, g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
  rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TaylorExpansionBound
