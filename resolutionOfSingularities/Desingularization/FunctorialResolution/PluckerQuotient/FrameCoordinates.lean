import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

abbrev FramePolynomialRing (R : Type u) [CommRing R] (r : ℕ) : Type u := MvPolynomial (Option (Fin r × Fin r)) R

abbrev frameDenominator (R : Type u) [CommRing R] (r : ℕ) (f : R) : MvPolynomial (Option (Fin r × Fin r)) R :=
  (MvPolynomial.X none : MvPolynomial (Option (Fin r × Fin r)) R) *
    (Matrix.of fun i j : Fin r => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det *
    MvPolynomial.C f

def frameAssignment {D : Type u} [CommRing D] (g : GL (Fin r) D) (l : D) : Option (Fin r × Fin r) → D :=
  fun o => Option.elim o l fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2

lemma eval₂_frameDenominator {D : Type u} [CommRing D] (σ : R →+* D) (g : GL (Fin r) D) (l : D) (f : R) :
    MvPolynomial.eval₂ σ (frameAssignment g l) (frameDenominator R r f) = l * ((GeneralLinearGroup.det g : Dˣ) : D) * σ f := by
  have hdet : MvPolynomial.eval₂ σ (frameAssignment g l)
      (Matrix.of fun i j : Fin r => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det =
      (g : Matrix (Fin r) (Fin r) D).det := by
    rw [← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
    congr 1
    ext i j
    simp [frameAssignment]
  simp only [frameDenominator, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hdet]
  simp [frameAssignment, Matrix.GeneralLinearGroup.val_det_apply]

lemma isUnit_eval_frameDenominator {D : Type u} [CommRing D] (σ : R →+* D) (g : GL (Fin r) D) (l : Dˣ) {f : R} (hf : IsUnit (σ f)) :
    IsUnit ((MvPolynomial.eval₂Hom σ (frameAssignment g (l : D))) (frameDenominator R r f)) := by
  rw [MvPolynomial.coe_eval₂Hom, eval₂_frameDenominator]
  exact (l.isUnit.mul (Units.isUnit _)).mul hf

def frameEval {D : Type u} [CommRing D] [Algebra k D] (f : R) (σ : R →ₐ[k] D) (g : GL (Fin r) D) (l : Dˣ)
    (hf : IsUnit (σ f)) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D :=
  { IsLocalization.Away.lift (frameDenominator R r f) (g := MvPolynomial.eval₂Hom σ.toRingHom (frameAssignment g (l : D)))
      (isUnit_eval_frameDenominator σ.toRingHom g l hf) with
    commutes' := fun c => by
      show IsLocalization.Away.lift _ _ (algebraMap k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) c) = _
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin r × Fin r)) R) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f),
        IsLocalization.Away.lift_eq]
      simp [MvPolynomial.algebraMap_apply] }

variable {D : Type u} [CommRing D] [Algebra k D] {f : R}

lemma frameEval_algebraMap (σ : R →ₐ[k] D) (g : GL (Fin r) D) (l : Dˣ) (hf : IsUnit (σ f))
    (p : MvPolynomial (Option (Fin r × Fin r)) R) :
    frameEval f σ g l hf (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) p) = MvPolynomial.eval₂ σ.toRingHom (frameAssignment g (l : D)) p := by
  exact IsLocalization.Away.lift_eq (frameDenominator R r f) (isUnit_eval_frameDenominator σ.toRingHom g l hf) p

lemma frameEval_coordinateValue {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (σ : R →ₐ[k] D)
    (g : GL (Fin r) D) (l : Dˣ) (hf : IsUnit (σ f)) (i : Fin L) :
    frameEval f σ g l hf (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i) = (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g i := by
  have hinv : frameEval f σ g l hf (IsLocalization.Away.invSelf (frameDenominator R r f)) *
      ((l : D) * ((GeneralLinearGroup.det g : Dˣ) : D) * σ f) = 1 := by
    have h := congrArg (frameEval f σ g l hf)
      (IsLocalization.Away.mul_invSelf (S := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (frameDenominator R r f))
    rw [map_mul, map_one, frameEval_algebraMap, AlgHom.toRingHom_eq_coe, eval₂_frameDenominator] at h
    rw [mul_comm]
    exact h
  have hquot : (l : D) * σ f * frameEval f σ g l hf (IsLocalization.Away.invSelf (frameDenominator R r f)) =
      ((GeneralLinearGroup.det g)⁻¹ : Dˣ) := by
    apply Units.eq_inv_of_mul_eq_one_left
    rw [← hinv]
    ring
  have hA : ∀ p : MvPolynomial (Option (Fin r × Fin r)) R,
      frameEval f σ g l hf (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) p) =
        MvPolynomial.eval₂ σ.toRingHom (frameAssignment g (l : D)) p :=
    frameEval_algebraMap σ g l hf
  have hnone : frameAssignment g (l : D) none = (l : D) := rfl
  have hE : MvPolynomial.eval₂ σ.toRingHom (frameAssignment g (l : D) ∘ some) (κ i) =
      MvPolynomial.eval₂ σ.toRingHom (fun ij : Fin r × Fin r => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (κ i) := rfl
  unfold _root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval
  simp only [map_mul, map_pow, hA, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_rename, hnone, hE]
  have hs : σ.toRingHom f = σ f := rfl
  rw [← hquot, hs]
  ring

def coordinateMap (f : R) {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) :
    MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f :=
  MvPolynomial.aeval (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N)

lemma coordinateMap_X (f : R) {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (i : Fin L) :
    coordinateMap (k := k) f κ N (MvPolynomial.X i) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i := by
  simp [coordinateMap]

lemma frameEval_comp_coordinateMap {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (σ : R →ₐ[k] D)
    (g : GL (Fin r) D) (l : Dˣ) (hf : IsUnit (σ f)) :
    (frameEval f σ g l hf).comp (coordinateMap f κ N) = MvPolynomial.aeval fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g i := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, coordinateMap_X, frameEval_coordinateValue, MvPolynomial.aeval_X]

def pointBase (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : R →ₐ[k] D :=
  φ.comp ((IsScalarTower.toAlgHom k (MvPolynomial (Option (Fin r × Fin r)) R) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)).comp
    (IsScalarTower.toAlgHom k R _))

lemma pointBase_apply (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (x : R) :
    pointBase φ x = φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.C x)) := rfl

lemma isUnit_map_frameDenominator (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) :
    IsUnit (φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X none)) *
      (Matrix.of fun i j : Fin r => φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X (some (i, j))))).det * pointBase φ f) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (frameDenominator R r f)).map φ
  have hdet := RingHom.map_det ((φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →+* D).comp
      (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)))
    (Matrix.of fun i j : Fin r => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R))
  simp only [frameDenominator, map_mul] at h
  rw [RingHom.comp_apply] at hdet
  rw [pointBase_apply]
  convert h using 2
  rw [RingHom.coe_coe] at hdet
  rw [hdet]
  congr 1

def pointScale (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : Dˣ :=
  (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_map_frameDenominator φ))).unit

def pointFrame (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : GL (Fin r) D :=
  ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_map_frameDenominator φ))) :
    IsUnit (Matrix.of fun i j : Fin r => φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X (some (i, j)))))).unit

lemma isUnit_pointBase_apply (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : IsUnit (pointBase φ f) := by
  exact isUnit_of_mul_isUnit_right (isUnit_map_frameDenominator φ)

lemma coe_pointScale (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) :
    ((pointScale φ : Dˣ) : D) = φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X none)) := by
  exact IsUnit.unit_spec _

lemma coe_pointFrame (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (i j : Fin r) :
    ((pointFrame φ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) i j = φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X (some (i, j)))) := by
  rw [pointFrame, IsUnit.unit_spec]
  rfl

lemma algHom_ext_frameCoordinateRing {φ ψ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D} (hR : ∀ x, φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.C x)) =
      ψ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.C x)))
    (hX : ∀ o, φ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X o)) = ψ (algebraMap (FramePolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (MvPolynomial.X o))) :
    φ = ψ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (frameDenominator R r f))
  apply MvPolynomial.ringHom_ext
  · intro x
    exact hR x
  · intro o
    exact hX o

lemma eq_frameEval (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : φ = frameEval f (pointBase φ) (pointFrame φ) (pointScale φ) (isUnit_pointBase_apply φ) := by
  apply algHom_ext_frameCoordinateRing
  · intro x
    rw [frameEval_algebraMap, MvPolynomial.eval₂_C]
    exact (pointBase_apply φ x).symm
  · intro o
    rw [frameEval_algebraMap, MvPolynomial.eval₂_X]
    rcases o with _ | ⟨i, j⟩
    · exact (coe_pointScale φ).symm
    · exact (coe_pointFrame φ i j).symm

lemma comp_coordinateMap {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (φ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) :
    φ.comp (coordinateMap f κ N) = MvPolynomial.aeval fun i => ((pointScale φ : Dˣ) : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N (pointBase φ) (pointFrame φ) i := by
  exact (congrArg (fun ψ => ψ.comp (coordinateMap f κ N)) (eq_frameEval φ)).trans
    (frameEval_comp_coordinateMap κ N (pointBase φ) (pointFrame φ) (pointScale φ) (isUnit_pointBase_apply φ))

end

end Desingularization.FunctorialResolution.PluckerQuotient
