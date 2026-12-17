import Desingularization.SemistableReduction.ImmediateRadicialExtensions.QuotientFractionFieldValue
import Desingularization.CompleteValuedFields.AmalgamationDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {C A B T : Type u} [CommRing C] [CommRing A] [CommRing B] [CommRing T] [Algebra C A]
  [Algebra C B]

noncomputable def tensorLiftRingHom (α : A →+* T) (β : B →+* T)
    (h : α.comp (algebraMap C A) = β.comp (algebraMap C B)) : A ⊗[C] B →+* T :=
  letI : Algebra C T := (α.comp (algebraMap C A)).toAlgebra
  (Algebra.TensorProduct.productMap (⟨α, fun _ => rfl⟩ : A →ₐ[C] T)
    (⟨β, fun c => (RingHom.congr_fun h c).symm⟩ : B →ₐ[C] T)).toRingHom

theorem tensorLiftRingHom_tmul (α : A →+* T) (β : B →+* T) (h : α.comp (algebraMap C A) = β.comp (algebraMap C B))
    (a : A) (b : B) : tensorLiftRingHom α β h (a ⊗ₜ b) = α a * β b := by
  simp [tensorLiftRingHom]

theorem funext_tmul_of_map_add {M : Type u} [AddCommGroup M] {f g : A ⊗[C] B → M}
    (hf : ∀ s t, f (s + t) = f s + f t) (hg : ∀ s t, g (s + t) = g s + g t)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  have f0 : f 0 = 0 := by have := hf 0 0; simp at this; exact this
  have g0 : g 0 = 0 := by have := hg 0 0; simp at this; exact this
  funext t
  induction t using TensorProduct.induction_on with
  | zero => rw [f0, g0]
  | tmul a b => exact h a b
  | add s t hs ht => rw [hf, hg, hs, ht]

theorem tensorProduct_ringHom_ext {f g : A ⊗[C] B →+* T} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  RingHom.ext (congrFun (funext_tmul_of_map_add (fun s t => map_add f s t) (fun s t => map_add g s t) h))

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

theorem isMultiplicativeSeminorm_of_mem_tensorSpectrum {x : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') : IsMultiplicativeSeminorm x :=
  ⟨map_mul_of_mem_tensorSpectrum hx, map_add_le_of_mem_tensorSpectrum hx, map_one_of_mem_tensorSpectrum hx, map_zero_of_mem_tensorSpectrum hx, apply_nonneg_of_mem_tensorSpectrum hx, map_neg_of_mem_tensorSpectrum hx⟩

theorem norm_comp_mem_tensorSpectrum {S : Type u} [NormedField S] [IsUltrametricDist S] (φ : N ⊗[C] N' →+* S)
    (h : ∀ a b, ‖φ (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖) : (fun t => ‖φ t‖) ∈ tensorSpectrum C N N' :=
  ⟨fun a b => by simp, fun a b => by
    show ‖φ (a + b)‖ ≤ max ‖φ a‖ ‖φ b‖
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _, h⟩

end

section
variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

noncomputable def tensorMapLeft (f : N →ₐ[C] N₂) : N ⊗[C] N' →ₐ[C] N₂ ⊗[C] N' :=
  Algebra.TensorProduct.map f (AlgHom.id C N')

theorem comp_tensorMapLeft_mem_tensorSpectrum (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {y : N₂ ⊗[C] N' → ℝ}
    (hy : y ∈ tensorSpectrum C N₂ N') : (fun t => y (tensorMapLeft f t)) ∈ tensorSpectrum C N N' :=
  ⟨fun a b => by simp [map_mul_of_mem_tensorSpectrum hy], fun a b => by simp only [map_add]; exact map_add_le_of_mem_tensorSpectrum hy _ _,
    fun a b => by simp [tensorMapLeft, apply_tmul_of_mem_tensorSpectrum hy, hf]⟩

theorem exists_comp_tensorMapLeft_eq (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {x : N ⊗[C] N' → ℝ}
    (hx : x ∈ tensorSpectrum C N N') : ∃ y ∈ tensorSpectrum C N₂ N', (fun t => y (tensorMapLeft f t)) = x := by
  have hx' := isMultiplicativeSeminorm_of_mem_tensorSpectrum hx
  let g₂ : N →+* FractionRing ((N ⊗[C] N') ⧸ kerIdeal x hx') :=
    (toFractionRingQuotient hx').comp Algebra.TensorProduct.includeLeftRingHom
  have hg₂ : ∀ a, ‖g₂ a‖ = ‖a‖ := by
    intro a
    simp only [g₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [norm_toFractionRingQuotient, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one]
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ :=
    hAm N N₂ _ f.toRingHom g₂ (fun a => ⟨hf a, hg₂ a⟩)
  let β : N' →+* S := f₂.comp ((toFractionRingQuotient hx').comp Algebra.TensorProduct.includeRight.toRingHom)
  have hcomp : f₁.comp (algebraMap C N₂) = β.comp (algebraMap C N') := by
    ext c
    have e1 := RingHom.congr_fun hc (algebraMap C N c)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e1
    simp only [β, g₂, RingHom.comp_apply, e1, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  let Φ := tensorLiftRingHom f₁ β hcomp
  refine ⟨fun t => ‖Φ t‖, norm_comp_mem_tensorSpectrum Φ fun a b => ?_, ?_⟩
  · rw [tensorLiftRingHom_tmul, norm_mul, h₁]
    simp only [β, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, h₂, norm_toFractionRingQuotient, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]
  · have e : Φ.comp (tensorMapLeft f).toRingHom = f₂.comp (toFractionRingQuotient hx') := by
      refine tensorProduct_ringHom_ext fun a b => ?_
      have e1 := RingHom.congr_fun hc a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1
      simp only [Φ, tensorMapLeft, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, tensorLiftRingHom_tmul, e1, β, g₂,
        Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    have := RingHom.congr_fun e t
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    simp only [this, h₂, norm_toFractionRingQuotient]

theorem isConnected_tensorSpectrum_of_isometry (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (h : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N₂ N')) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      IsConnected (tensorSpectrum C N N') := by
  intro N' _ _ _
  have e : tensorSpectrum C N N' = (fun y : N₂ ⊗[C] N' → ℝ => fun t => y (tensorMapLeft f t)) '' tensorSpectrum C N₂ N' := by
    ext x
    constructor
    · intro hx; exact exists_comp_tensorMapLeft_eq hAm f hf hx
    · rintro ⟨y, hy, rfl⟩; exact comp_tensorMapLeft_mem_tensorSpectrum f hf hy
  rw [e]
  exact (h N').image _ (continuous_pi fun t => continuous_apply _).continuousOn

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
