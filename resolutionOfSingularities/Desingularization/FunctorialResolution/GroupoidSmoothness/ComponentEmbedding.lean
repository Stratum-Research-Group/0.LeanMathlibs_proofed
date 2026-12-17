import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparabilityOfProducts
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable {R : Type u} [CommRing R] [IsDomain R]
variable {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
variable {ι κ : Type u} (M : ι → Type u) (N : κ → Type u) [∀ i, CommRing (M i)] [∀ j, CommRing (N j)]
  [∀ i, Algebra (FractionRing R) (M i)] [∀ j, Algebra (FractionRing R) (N j)]
  [∀ i, Algebra R (M i)] [∀ j, Algebra R (N j)]
  [∀ i, IsScalarTower R (FractionRing R) (M i)] [∀ j, IsScalarTower R (FractionRing R) (N j)]

lemma pi_pi_tensor_eq_zero {F : Type u} [Field F] (M : ι → Type u) (N : κ → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [∀ j, AddCommGroup (N j)] [∀ j, Module F (N j)]
    (z : (∀ i, M i) ⊗[F] (∀ j, N j))
    (hz : ∀ i j, TensorProduct.map (LinearMap.proj i : (∀ i, M i) →ₗ[F] M i)
      (LinearMap.proj j : (∀ j, N j) →ₗ[F] N j) z = 0) : z = 0 := by
  refine pi_tensor_eq_zero (F := F) (K' := ∀ j, N j) M z fun i => ?_
  set w := LinearMap.rTensor (∀ j, N j) (LinearMap.proj i : (∀ i, M i) →ₗ[F] M i) z with hw
  have hcomm : TensorProduct.comm F (M i) (∀ j, N j) w = 0 := by
    refine pi_tensor_eq_zero (F := F) (K' := M i) N _ fun j => ?_
    have hmaps : (LinearMap.rTensor (M i) (LinearMap.proj j : (∀ j, N j) →ₗ[F] N j)) ∘ₗ
        (TensorProduct.comm F (M i) (∀ j, N j)).toLinearMap ∘ₗ
          (LinearMap.rTensor (∀ j, N j) (LinearMap.proj i : (∀ i, M i) →ₗ[F] M i)) =
        (TensorProduct.comm F (M i) (N j)).toLinearMap ∘ₗ
          TensorProduct.map (LinearMap.proj i : (∀ i, M i) →ₗ[F] M i)
            (LinearMap.proj j : (∀ j, N j) →ₗ[F] N j) := by
      apply TensorProduct.ext'
      intro x y
      simp
    have := LinearMap.congr_fun hmaps z
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at this
    rw [hw, this, hz i j, map_zero]
  exact (LinearEquiv.map_eq_zero_iff _).1 hcomm

def piTensorMap (φ₁ : A₁ →ₐ[R] ∀ i, M i) (φ₂ : A₂ →ₐ[R] ∀ j, N j) :
    A₁ ⊗[R] A₂ →ₐ[R] ∀ p : ι × κ, M p.1 ⊗[FractionRing R] N p.2 :=
  Algebra.TensorProduct.lift
    (AlgHom.pi fun p => (Algebra.TensorProduct.includeLeft (R := FractionRing R) (S := R)
      (A := M p.1) (B := N p.2)).comp ((Pi.evalAlgHom R M p.1).comp φ₁))
    (AlgHom.pi fun p => ((Algebra.TensorProduct.includeRight (R := FractionRing R)
      (A := M p.1) (B := N p.2)).restrictScalars R).comp ((Pi.evalAlgHom R N p.2).comp φ₂))
    (fun _ _ => Commute.all _ _)

variable {M N} in
@[simp]
theorem piTensorMap_tmul (φ₁ : A₁ →ₐ[R] ∀ i, M i) (φ₂ : A₂ →ₐ[R] ∀ j, N j) (a : A₁) (b : A₂)
    (p : ι × κ) : piTensorMap M N φ₁ φ₂ (a ⊗ₜ b) p = φ₁ a p.1 ⊗ₜ φ₂ b p.2 := by
  simp [piTensorMap, Algebra.TensorProduct.tmul_mul_tmul]

variable {M N} in
theorem piTensorMap_injective [Module.Flat R A₂] (φ₁ : A₁ →ₐ[R] ∀ i, M i) (φ₂ : A₂ →ₐ[R] ∀ j, N j)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) :
    Function.Injective (piTensorMap M N φ₁ φ₂) := by
  haveI : Module.Flat R (FractionRing R) := IsLocalization.flat (FractionRing R) (nonZeroDivisors R)
  haveI : Module.Flat R (∀ i, M i) := Module.Flat.trans R (FractionRing R) (∀ i, M i)
  have hL1 : Function.Injective (TensorProduct.map φ₁.toLinearMap φ₂.toLinearMap) := by
    rw [← LinearMap.lTensor_comp_rTensor]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _ h₂).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ h₁)
  let e := TensorProduct.equivOfCompatibleSMul R (FractionRing R) (FractionRing R) (∀ i, M i) (∀ j, N j)
  let L3 : (∀ i, M i) ⊗[FractionRing R] (∀ j, N j) →ₗ[FractionRing R]
      ∀ p : ι × κ, M p.1 ⊗[FractionRing R] N p.2 :=
    LinearMap.pi fun p => TensorProduct.map (LinearMap.proj p.1) (LinearMap.proj p.2)
  have hL3 : Function.Injective L3 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact pi_pi_tensor_eq_zero M N z fun i j => congrFun hz (i, j)
  have key : ∀ x, piTensorMap M N φ₁ φ₂ x =
      L3 (e.symm (TensorProduct.map φ₁.toLinearMap φ₂.toLinearMap x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      funext p
      rw [piTensorMap_tmul]
      have he : e.symm (TensorProduct.map φ₁.toLinearMap φ₂.toLinearMap (a ⊗ₜ b)) =
          φ₁ a ⊗ₜ[FractionRing R] φ₂ b := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      rw [he]
      simp [L3]
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, map_add]
  intro x y hxy
  rw [key, key] at hxy
  exact hL1 (e.symm.injective (hL3 hxy))

end

section

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] (r : ℕ)

def componentEmbedding (I : Ideal (FrameGroupoidRing k R r)) :
    FrameGroupoidRing k R r ⧸ separablePart k R r I →+* ∀ P : separableComponents k R r I, FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r))) :=
  Ideal.Quotient.lift _ (RingHom.pi fun P =>
      (algebraMap _ (FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r))))).comp
        (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r))))
    (fun a ha => funext fun P => by
      show algebraMap _ _ (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r)) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (sInf_le P.2 ha), map_zero])

variable {k R r}

theorem componentEmbedding_mk {I : Ideal (FrameGroupoidRing k R r)} (a : FrameGroupoidRing k R r) (P : separableComponents k R r I) :
    componentEmbedding k R r I (Ideal.Quotient.mk (separablePart k R r I) a) P = algebraMap _ _ (Ideal.Quotient.mk (P : Ideal _) a) := rfl

lemma mk_sourceMap_ne_zero {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) {f : R} (hf : f ≠ 0) :
    Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r)) (sourceMap k R r f) ≠ 0 := by
  have h := P.2.2.2.1
  unfold IsSeparableHom IsSeparableOver at h
  intro h0
  apply hf
  apply h.1
  change (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r))) (sourceMap k R r f) =
    (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r))) (sourceMap k R r 0)
  rw [h0, map_zero, map_zero]

lemma mk_targetMap_ne_zero {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) {f : R} (hf : f ≠ 0) :
    Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r)) (targetMap k R r f) ≠ 0 := by
  have h := P.2.2.2.2
  unfold IsSeparableHom IsSeparableOver at h
  intro h0
  apply hf
  apply h.1
  change (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r))) (targetMap k R r f) =
    (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r))) (targetMap k R r 0)
  rw [h0, map_zero, map_zero]

lemma isUnit_componentEmbedding_source_mul_target {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hf : f ≠ 0) :
    IsUnit (componentEmbedding k R r I (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))) := by
  rw [Pi.isUnit_iff]
  intro P
  haveI : (P : Ideal (FrameGroupoidRing k R r)).IsPrime := P.2.1
  rw [componentEmbedding_mk, isUnit_iff_ne_zero]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
  rw [map_mul]
  exact mul_ne_zero (mk_sourceMap_ne_zero P hf) (mk_targetMap_ne_zero P hf)

variable (k R r) in
def componentEmbeddingAway (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) :
    SeparablePartAway k R r I f →+* ∀ P : separableComponents k R r I, FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r))) :=
  IsLocalization.Away.lift _ (isUnit_componentEmbedding_source_mul_target hf)

theorem componentEmbeddingAway_algebraMap {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hf : f ≠ 0) (a : FrameGroupoidRing k R r)
    (P : separableComponents k R r I) :
    componentEmbeddingAway k R r I hf (algebraMap _ _ (Ideal.Quotient.mk (separablePart k R r I) a)) P =
      algebraMap _ _ (Ideal.Quotient.mk (P : Ideal _) a) := by
  unfold componentEmbeddingAway
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem componentEmbeddingAway_sourceAway {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hf : f ≠ 0) (x : R) (P : separableComponents k R r I) :
    componentEmbeddingAway k R r I hf (sourceAway k R r I f x) P =
      algebraMap _ _ (Ideal.Quotient.mk (P : Ideal _) (sourceMap k R r x)) := by
  have hx : sourceAway k R r I f x = algebraMap _ (SeparablePartAway k R r I f)
      (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r x)) := rfl
  rw [hx, componentEmbeddingAway_algebraMap]

theorem componentEmbeddingAway_targetAway {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hf : f ≠ 0) (x : R) (P : separableComponents k R r I) :
    componentEmbeddingAway k R r I hf (targetAway k R r I f x) P =
      algebraMap _ _ (Ideal.Quotient.mk (P : Ideal _) (targetMap k R r x)) := by
  have hx : targetAway k R r I f x = algebraMap _ (SeparablePartAway k R r I f)
      (Ideal.Quotient.mk (separablePart k R r I) (targetMap k R r x)) := rfl
  rw [hx, componentEmbeddingAway_algebraMap]

theorem componentEmbedding_injective (I : Ideal (FrameGroupoidRing k R r)) : Function.Injective (componentEmbedding k R r I) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq]
  unfold separablePart
  rw [Submodule.mem_sInf]
  intro P hP
  have h := congrFun hxy ⟨P, hP⟩
  rw [componentEmbedding_mk, componentEmbedding_mk] at h
  exact Ideal.Quotient.eq.1
    (IsFractionRing.injective (FrameGroupoidRing k R r ⧸ P) (FractionRing (FrameGroupoidRing k R r ⧸ P)) h)

theorem componentEmbeddingAway_injective (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) :
    Function.Injective (componentEmbeddingAway k R r I hf) := by
  unfold componentEmbeddingAway IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro x y
  constructor
  · intro h
    have h' := congrArg (IsLocalization.Away.lift _ (isUnit_componentEmbedding_source_mul_target (I := I) hf)) h
    rwa [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h'
  · intro h
    rw [componentEmbedding_injective I h]

end

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
