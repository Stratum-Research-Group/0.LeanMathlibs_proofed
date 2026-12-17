import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AbsoluteValuesOfPoints
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {C A B T : Type u} [CommRing C] [CommRing A] [CommRing B] [CommRing T] [Algebra C A]
  [Algebra C B]

noncomputable def liftRingHom (α : A →+* T) (β : B →+* T)
    (h : α.comp (algebraMap C A) = β.comp (algebraMap C B)) : A ⊗[C] B →+* T :=
  letI : Algebra C T := (α.comp (algebraMap C A)).toAlgebra
  (Algebra.TensorProduct.productMap (⟨α, fun _ => rfl⟩ : A →ₐ[C] T)
    (⟨β, fun c => (RingHom.congr_fun h c).symm⟩ : B →ₐ[C] T)).toRingHom

theorem liftRingHom_tmul (α : A →+* T) (β : B →+* T) (h : α.comp (algebraMap C A) = β.comp (algebraMap C B))
    (a : A) (b : B) : liftRingHom α β h (a ⊗ₜ b) = α a * β b := by
  simp [liftRingHom]

theorem tensorProduct_funext {M : Type u} [AddCommGroup M] {f g : A ⊗[C] B → M}
    (hf : ∀ s t, f (s + t) = f s + f t) (hg : ∀ s t, g (s + t) = g s + g t)
    (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  have f0 : f 0 = 0 := by have := hf 0 0; simp at this; exact this
  have g0 : g 0 = 0 := by have := hg 0 0; simp at this; exact this
  funext t
  induction t using TensorProduct.induction_on with
  | zero => rw [f0, g0]
  | tmul a b => exact h a b
  | add s t hs ht => rw [hf, hg, hs, ht]

theorem ringHom_ext_tensorProduct {f g : A ⊗[C] B →+* T} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  RingHom.ext (congrFun (tensorProduct_funext (fun s t => map_add f s t) (fun s t => map_add g s t) h))

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

theorem isPoint_of_mem {x : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') : IsMultiplicativeSeminorm x :=
  ⟨spectralNorm_mul hx, spectralNorm_add hx, spectralNorm_one hx, spectralNorm_zero hx, spectralNorm_nonneg hx, spectralNorm_neg hx⟩

theorem mem_of_ringHom {S : Type u} [NormedField S] [IsUltrametricDist S] (φ : N ⊗[C] N' →+* S)
    (h : ∀ a b, ‖φ (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖) : (fun t => ‖φ t‖) ∈ specPair C N N' :=
  ⟨fun a b => by simp, fun a b => by
    show ‖φ (a + b)‖ ≤ max ‖φ a‖ ‖φ b‖
    rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _, h⟩

end

section
variable {C N N₂ N' : Type u} [NormedField C] [NormedField N] [NormedField N₂] [NormedField N']
  [IsUltrametricDist N] [IsUltrametricDist N₂] [IsUltrametricDist N']
  [NormedAlgebra C N] [NormedAlgebra C N₂] [NormedAlgebra C N']

noncomputable def restrictionLinear (f : N →ₐ[C] N₂) : N ⊗[C] N' →ₐ[C] N₂ ⊗[C] N' :=
  Algebra.TensorProduct.map f (AlgHom.id C N')

theorem restrict_mem (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {y : N₂ ⊗[C] N' → ℝ}
    (hy : y ∈ specPair C N₂ N') : (fun t => y (restrictionLinear f t)) ∈ specPair C N N' :=
  ⟨fun a b => by simp [spectralNorm_mul hy], fun a b => by simp only [map_add]; exact spectralNorm_add hy _ _,
    fun a b => by simp [restrictionLinear, spectralNorm_tmul hy, hf]⟩

theorem restrict_surjective (hAm : amalgamation.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖) {x : N ⊗[C] N' → ℝ}
    (hx : x ∈ specPair C N N') : ∃ y ∈ specPair C N₂ N', (fun t => y (restrictionLinear f t)) = x := by
  have hx' := isPoint_of_mem hx
  let g₂ : N →+* FractionRing ((N ⊗[C] N') ⧸ kernelIdeal x hx') :=
    (pointInclusion hx').comp Algebra.TensorProduct.includeLeftRingHom
  have hg₂ : ∀ a, ‖g₂ a‖ = ‖a‖ := by
    intro a
    simp only [g₂, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [norm_inclusion, spectralNorm_tmul hx, norm_one, mul_one]
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ :=
    hAm N N₂ _ f.toRingHom g₂ (fun a => ⟨hf a, hg₂ a⟩)
  let β : N' →+* S := f₂.comp ((pointInclusion hx').comp Algebra.TensorProduct.includeRight.toRingHom)
  have hcomp : f₁.comp (algebraMap C N₂) = β.comp (algebraMap C N') := by
    ext c
    have e1 := RingHom.congr_fun hc (algebraMap C N c)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at e1
    simp only [β, g₂, RingHom.comp_apply, e1, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  let Φ := liftRingHom f₁ β hcomp
  refine ⟨fun t => ‖Φ t‖, mem_of_ringHom Φ fun a b => ?_, ?_⟩
  · rw [liftRingHom_tmul, norm_mul, h₁]
    simp only [β, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, h₂, norm_inclusion, spectralNorm_tmul hx, norm_one, one_mul]
  · have e : Φ.comp (restrictionLinear f).toRingHom = f₂.comp (pointInclusion hx') := by
      refine ringHom_ext_tensorProduct fun a b => ?_
      have e1 := RingHom.congr_fun hc a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1
      simp only [Φ, restrictionLinear, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, liftRingHom_tmul, e1, β, g₂,
        Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    funext t
    have := RingHom.congr_fun e t
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    simp only [this, h₂, norm_inclusion]

theorem isConnectedAt_of_le (hAm : amalgamation.{u}) (f : N →ₐ[C] N₂) (hf : ∀ a, ‖f a‖ = ‖a‖)
    (h : ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      _root_.IsConnected (specPair C N₂ N')) :
    ∀ (N' : Type u) [NormedField N'] [IsUltrametricDist N'] [NormedAlgebra C N'],
      _root_.IsConnected (specPair C N N') := by
  intro N' _ _ _
  have e : specPair C N N' = (fun y : N₂ ⊗[C] N' → ℝ => fun t => y (restrictionLinear f t)) '' specPair C N₂ N' := by
    ext x
    constructor
    · intro hx; exact restrict_surjective hAm f hf hx
    · rintro ⟨y, hy, rfl⟩; exact restrict_mem f hf hy
  rw [e]
  exact (h N').image _ (continuous_pi fun t => continuous_apply _).continuousOn

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
