import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

def tensorOfPair {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) : R ⊗[k] R →+* D :=
  letI : Algebra k D := (σ.comp (algebraMap k R)).toAlgebra
  (Algebra.TensorProduct.productMap (R := k)
    ({ σ with commutes' := fun _ ↦ rfl } : R →ₐ[k] D)
    ({ τ with commutes' := fun c ↦ (hk c).symm } : R →ₐ[k] D)).toRingHom

theorem tensorOfPair_tmul {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (a b : R) :
    tensorOfPair σ τ hk (a ⊗ₜ b) = σ a * τ b := by
  simp [tensorOfPair, Algebra.TensorProduct.productMap_apply_tmul]

def framePoint {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c))
    (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) : FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det
    (g := MvPolynomial.eval₂Hom (tensorOfPair σ τ hk) (fun p ↦ M p.1 p.2)) (by
      rw [RingHom.map_det]
      convert hM
      ext i j
      simp [genericMatrixPolynomial])

variable {D : Type u} [CommRing D]

@[simp] theorem pointSource_framePoint (σ τ : R →+* D) (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c))
    (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) : pointSource (framePoint σ τ hk M hM) = σ := by
  ext a
  simp [pointSource, sourceMap, framePoint, IsLocalization.Away.lift_eq, tensorOfPair_tmul]

@[simp] theorem pointTarget_framePoint (σ τ : R →+* D) (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c))
    (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) : pointTarget (framePoint σ τ hk M hM) = τ := by
  ext a
  simp [pointTarget, targetMap, framePoint, IsLocalization.Away.lift_eq, tensorOfPair_tmul]

@[simp] theorem pointMatrix_framePoint (σ τ : R →+* D) (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c))
    (M : Matrix (Fin r) (Fin r) D) (hM : IsUnit M.det) : pointMatrix (framePoint σ τ hk M hM) = M := by
  ext i j
  simp only [pointMatrix, genericMatrix, Matrix.map_apply, framePoint]
  rw [IsLocalization.Away.lift_eq]
  simp [genericMatrixPolynomial]

theorem point_ext {y z : FrameGroupoidRing k R r →+* D} (hs : pointSource y = pointSource z)
    (ht : pointTarget y = pointTarget z) (hm : pointMatrix y = pointMatrix z) : y = z := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (genericMatrixPolynomial k R r).det)
  apply MvPolynomial.ringHom_ext
  · intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : (a ⊗ₜ[k] b : R ⊗[k] R) = (a ⊗ₜ 1) * (1 ⊗ₜ b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hs' := congrArg (fun f => f a) hs
      have ht' := congrArg (fun f => f b) ht
      simp only [pointSource, pointTarget, sourceMap, targetMap, RingHom.comp_apply,
        Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Algebra.TensorProduct.includeRight_apply] at hs' ht'
      simp only [RingHom.comp_apply, e, map_mul, hs', ht']
    | add a b ha hb =>
      simp only [RingHom.comp_apply, map_add] at *
      rw [ha, hb]
  · intro p
    have := congrFun (congrFun hm p.1) p.2
    simpa [pointMatrix, genericMatrix, genericMatrixPolynomial] using this

theorem pointSource_pointTarget_algebraMap (x : FrameGroupoidRing k R r →+* D) (c : k) :
    pointSource x (algebraMap k R c) = pointTarget x (algebraMap k R c) := by
  simp only [pointSource, pointTarget, sourceMap, targetMap, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply]
  congr 3
  rw [Algebra.algebraMap_eq_smul_one]
  exact TensorProduct.smul_tmul _ _ _

theorem isUnit_det_pointMatrix (x : FrameGroupoidRing k R r →+* D) : IsUnit (pointMatrix x).det := by
  have h : IsUnit (genericMatrix k R r).det := by
    rw [genericMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit (genericMatrixPolynomial k R r).det
  simpa [pointMatrix, RingHom.map_det] using h.map x

@[simp] theorem pointSource_comp (x : FrameGroupoidRing k R r →+* D) {D' : Type u} [CommRing D'] (φ : D →+* D') :
    pointSource (φ.comp x) = φ.comp (pointSource x) := rfl

@[simp] theorem pointTarget_comp (x : FrameGroupoidRing k R r →+* D) {D' : Type u} [CommRing D'] (φ : D →+* D') :
    pointTarget (φ.comp x) = φ.comp (pointTarget x) := rfl

@[simp] theorem pointMatrix_comp (x : FrameGroupoidRing k R r →+* D) {D' : Type u} [CommRing D'] (φ : D →+* D') :
    pointMatrix (φ.comp x) = (pointMatrix x).map φ := by
  ext i j; simp [pointMatrix]

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
