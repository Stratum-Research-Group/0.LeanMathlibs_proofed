import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.OrbitSeparation.WordsAndWeights
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

lemma sourceHom_algebraMap (c : k) : sourceMap k R r (algebraMap k R c) = targetMap k R r (algebraMap k R c) := by
  show algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)
      (MvPolynomial.C (algebraMap k R c ⊗ₜ[k] (1 : R))) =
    algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)
      (MvPolynomial.C ((1 : R) ⊗ₜ[k] algebraMap k R c))
  rw [Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul]

lemma algebraMap_pairCoordinateRing (c : k) : algebraMap k (FrameGroupoidRing k R r) c = sourceMap k R r (algebraMap k R c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r),
    MvPolynomial.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
  rfl

lemma source_algebraMap_eq_target {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) (c : k) :
    pointSource x (algebraMap k R c) = pointTarget x (algebraMap k R c) := by
  change x (sourceMap k R r (algebraMap k R c)) = x (targetMap k R r (algebraMap k R c))
  rw [sourceHom_algebraMap]

lemma map_det_genericPairMatrix {D : Type u} [CommRing D] (ψ : MvPolynomial (Fin r × Fin r) (R ⊗[k] R) →+* D)
    (M : Matrix (Fin r) (Fin r) D) (hψ : ∀ ij, ψ (MvPolynomial.X ij) = M ij.1 ij.2) :
    ψ (genericMatrixPolynomial k R r).det = M.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [genericMatrixPolynomial, hψ]

def mkPolynomialPoint {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) :
    MvPolynomial (Fin r × Fin r) (R ⊗[k] R) →+* D :=
  letI : Algebra k D := (σ.comp (algebraMap k R)).toAlgebra
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap
      ({ σ with commutes' := fun _ => rfl } : R →ₐ[k] D)
      ({ τ with commutes' := fun c => (hk c).symm } : R →ₐ[k] D)).toRingHom
    fun ij => M ij.1 ij.2

lemma mkPolynomialPoint_X {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (ij) :
    mkPolynomialPoint σ τ hk M (MvPolynomial.X ij) = M ij.1 ij.2 := by
  simp only [mkPolynomialPoint, MvPolynomial.eval₂Hom_X']

lemma mkPolynomialPoint_C_tmul {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D) (a b : R) :
    mkPolynomialPoint σ τ hk M (MvPolynomial.C (a ⊗ₜ[k] b)) = σ a * τ b := by
  letI : Algebra k D := (σ.comp (algebraMap k R)).toAlgebra
  simp only [mkPolynomialPoint, MvPolynomial.eval₂Hom_C]
  exact Algebra.TensorProduct.productMap_apply_tmul _ _ a b

def mkPoint {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D)
    (hM : IsUnit M.det) : FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det (g := mkPolynomialPoint σ τ hk M)
    (by rw [map_det_genericPairMatrix _ M (mkPolynomialPoint_X σ τ hk M)]; exact hM)

section

variable {D : Type u} [CommRing D] (σ τ : R →+* D)
    (hk : ∀ c : k, σ (algebraMap k R c) = τ (algebraMap k R c)) (M : Matrix (Fin r) (Fin r) D)
    (hM : IsUnit M.det)

lemma mkPoint_algebraMap (p : MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) :
    mkPoint σ τ hk M hM (algebraMap _ (FrameGroupoidRing k R r) p) = mkPolynomialPoint σ τ hk M p := by
  exact IsLocalization.Away.lift_eq _ _ p

lemma source_mkPoint : pointSource (mkPoint σ τ hk M hM) = σ := by
  ext a
  rw [pointSource, RingHom.comp_apply, sourceMap, RingHom.comp_apply, RingHom.comp_apply, mkPoint_algebraMap,
    Algebra.TensorProduct.includeLeftRingHom_apply, mkPolynomialPoint_C_tmul, map_one, mul_one]

lemma target_mkPoint : pointTarget (mkPoint σ τ hk M hM) = τ := by
  ext a
  rw [pointTarget, RingHom.comp_apply, targetMap, RingHom.comp_apply, RingHom.comp_apply, mkPoint_algebraMap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
    mkPolynomialPoint_C_tmul, map_one, one_mul]

lemma matrix_mkPoint : pointMatrix (mkPoint σ τ hk M hM) = M := by
  ext i j
  rw [pointMatrix, Matrix.map_apply, genericMatrix, Matrix.map_apply, mkPoint_algebraMap, genericMatrixPolynomial,
    Matrix.of_apply, mkPolynomialPoint_X]

end

def pointToAlgHom {D : Type u} [CommRing D] [Algebra k D] (x : FrameGroupoidRing k R r →+* D) (σ : R →ₐ[k] D)
    (hx : pointSource x = σ.toRingHom) : FrameGroupoidRing k R r →ₐ[k] D :=
  { x with
    commutes' := fun c => by
      change x (algebraMap k (FrameGroupoidRing k R r) c) = _
      rw [algebraMap_pairCoordinateRing, ← RingHom.comp_apply, ← pointSource, hx]
      exact σ.commutes c }

def letterEntry : Letter r → FrameGroupoidRing k R r
  | none => 1
  | some ab => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k R r ab.1 ab.2

variable {P d : ℕ}

def wordElement (ρs : Fin P → R) (i : Fin P × Word r d) : FrameGroupoidRing k R r :=
  targetMap k R r (ρs i.1) * ∏ l, letterEntry (i.2 l)

lemma apply_wordElement {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) (ρs : Fin P → R) (i : Fin P × Word r d) :
    x (wordElement ρs i) = pointTarget x (ρs i.1) * wordValue (pointMatrix x) i.2 := by
  simp only [wordElement, map_mul, map_prod, wordValue]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  generalize i.2 l = a
  cases a with
  | none => simp [letterEntry, letterValue]
  | some ab => simp [letterEntry, letterValue, pointMatrix]

variable [IsDomain R]

def toLocalizedQuotient (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp (Ideal.Quotient.mk (separablePart k R r I))

lemma isUnit_toLocalizedQuotient_target (I : Ideal (FrameGroupoidRing k R r)) (f : R) : IsUnit (toLocalizedQuotient I f (targetMap k R r f)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := SeparablePartAway k R r I f)
    (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
  have e : algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f)
      (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f)) =
      toLocalizedQuotient I f (sourceMap k R r f) * toLocalizedQuotient I f (targetMap k R r f) := by
    rw [← map_mul]; rfl
  exact isUnit_of_mul_isUnit_right (e ▸ h)

lemma isPoint_toLocalizedQuotient (I : Ideal (FrameGroupoidRing k R r)) (f : R) : IsPointOf (separablePart k R r I) (toLocalizedQuotient I f) := by
  intro z hz
  rw [RingHom.mem_ker, toLocalizedQuotient, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero]

def factorLocalizedQuotient (I : Ideal (FrameGroupoidRing k R r)) (f : R) {D : Type u} [CommRing D] (y : FrameGroupoidRing k R r →+* D)
    (hy : IsPointOf (separablePart k R r I) y) (hs : IsUnit (y (sourceMap k R r f))) (ht : IsUnit (y (targetMap k R r f))) :
    SeparablePartAway k R r I f →+* D :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
    (g := Ideal.Quotient.lift (separablePart k R r I) y hy) (by simp only [map_mul, Ideal.Quotient.lift_mk]; exact hs.mul ht)

lemma factorLocalizedQuotient_toLocalizedQuotient (I : Ideal (FrameGroupoidRing k R r)) (f : R) {D : Type u} [CommRing D] (y : FrameGroupoidRing k R r →+* D)
    (hy : IsPointOf (separablePart k R r I) y) (hs : IsUnit (y (sourceMap k R r f))) (ht : IsUnit (y (targetMap k R r f)))
    (z : FrameGroupoidRing k R r) : factorLocalizedQuotient I f y hy hs ht (toLocalizedQuotient I f z) = y z := by
  simp only [factorLocalizedQuotient, toLocalizedQuotient, RingHom.comp_apply,
    IsLocalization.Away.lift_eq]
  exact Ideal.Quotient.lift_mk _ _ _

end

end Desingularization.FunctorialResolution.OrbitSeparation
