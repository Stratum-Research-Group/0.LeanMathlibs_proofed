import Desingularization.FunctorialResolution.JetTubes.JetSetup.UniversalFrames
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {B : Type u} [CommRing B] [Algebra k B]

def framePolyEval (σ : powerSubalgebra k Q.baseIdeal q →+* B) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) :
    MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* B :=
  MvPolynomial.eval₂Hom σ (fun o => match o with
    | none => l
    | some (a, b) => G a b)

lemma framePolyEval_den_isUnit (σ : powerSubalgebra k Q.baseIdeal q →+* B) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B)
    (hu : IsUnit (l * G.det * σ S.f)) :
    IsUnit (S.framePolyEval σ G l ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
      (Matrix.of fun a b : Fin S.jetData.rank =>
        (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
      MvPolynomial.C S.f)) := by
  have hdet : S.framePolyEval σ G l (Matrix.of fun a b : Fin S.jetData.rank =>
      (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det = G.det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [framePolyEval]
  rw [map_mul, map_mul, hdet]
  simpa [framePolyEval] using hu

def frameRingLift (σ : powerSubalgebra k Q.baseIdeal q →+* B) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) (hu : IsUnit (l * G.det * σ S.f)) :
    MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* B :=
  IsLocalization.Away.lift _ (S.framePolyEval_den_isUnit σ G l hu)

def pointOfCoordinatesRingHom (σ : powerSubalgebra k Q.baseIdeal q →+* B) (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) (hu : IsUnit (l * G.det * σ S.f))
    (t : B) (av : Fin S.L → B) (xv : Fin S.jetData.rank → B) : S.ParameterRing →+* B :=
  MvPolynomial.eval₂Hom (S.frameRingLift σ G l hu) (fun o => match o with
    | none => t
    | some (Sum.inl a) => av a
    | some (Sum.inr b) => xv b)

def pointOfCoordinates (σ : powerSubalgebra k Q.baseIdeal q →+* B) (hσ : ∀ c : k, σ (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k B c)
    (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) (hu : IsUnit (l * G.det * σ S.f))
    (t : B) (av : Fin S.L → B) (xv : Fin S.jetData.rank → B) : S.ParameterRing →ₐ[k] B :=
  { S.pointOfCoordinatesRingHom σ G l hu t av xv with
    commutes' := fun c => by
      show S.pointOfCoordinatesRingHom σ G l hu t av xv (algebraMap k S.ParameterRing c) = _
      rw [MvPolynomial.algebraMap_apply, pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
          (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f), frameRingLift, IsLocalization.Away.lift_eq, MvPolynomial.algebraMap_apply, framePolyEval,
        MvPolynomial.eval₂Hom_C, hσ] }

variable (σ : powerSubalgebra k Q.baseIdeal q →+* B) (hσ : ∀ c : k, σ (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k B c)
  (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) (hu : IsUnit (l * G.det * σ S.f))
  (t : B) (av : Fin S.L → B) (xv : Fin S.jetData.rank → B)

lemma pointOfCoordinates_base (c : powerSubalgebra k Q.baseIdeal q) : S.pointOfCoordinates σ hσ G l hu t av xv (S.universalScalar c) = σ c := by
  show S.pointOfCoordinatesRingHom σ G l hu t av xv (MvPolynomial.C (algebraMap _ _ c)) = σ c
  rw [pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_C,
    IsScalarTower.algebraMap_apply (powerSubalgebra k Q.baseIdeal q) (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
      (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f), frameRingLift, IsLocalization.Away.lift_eq, MvPolynomial.algebraMap_eq, framePolyEval,
    MvPolynomial.eval₂Hom_C]

lemma pointOfCoordinates_C (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    S.pointOfCoordinates σ hσ G l hu t av xv (MvPolynomial.C z) = S.frameRingLift σ G l hu z := by
  show S.pointOfCoordinatesRingHom σ G l hu t av xv (MvPolynomial.C z) = _
  rw [pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_C]

lemma pointOfCoordinates_frameMatrix : S.universalFrameMatrix.map (S.pointOfCoordinates σ hσ G l hu t av xv) = G := by
  ext i j
  rw [Matrix.map_apply]
  show S.pointOfCoordinates σ hσ G l hu t av xv (MvPolynomial.C (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X (some (i, j))))) = G i j
  rw [pointOfCoordinates_C, frameRingLift, IsLocalization.Away.lift_eq, framePolyEval, MvPolynomial.eval₂Hom_X']

lemma pointOfCoordinates_parameter : S.pointOfCoordinates σ hσ G l hu t av xv (MvPolynomial.X none) = t := by
  show S.pointOfCoordinatesRingHom σ G l hu t av xv (MvPolynomial.X none) = t
  rw [pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_X']

lemma pointOfCoordinates_coordinate (b : Fin S.jetData.rank) : S.pointOfCoordinates σ hσ G l hu t av xv (MvPolynomial.X (some (Sum.inr b))) = xv b := by
  show S.pointOfCoordinatesRingHom σ G l hu t av xv (MvPolynomial.X (some (Sum.inr b))) = xv b
  rw [pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_X']

lemma pointOfCoordinates_offset (a : Fin S.L) : S.pointOfCoordinates σ hσ G l hu t av xv (MvPolynomial.X (some (Sum.inl a))) = av a := by
  show S.pointOfCoordinatesRingHom σ G l hu t av xv (MvPolynomial.X (some (Sum.inl a))) = av a
  rw [pointOfCoordinatesRingHom, MvPolynomial.eval₂Hom_X']

lemma pointOfCoordinates_frameCoordinate (X : Fin S.jetData.rank → B) (hx : xv = Matrix.vecMul X G) (l' : Fin S.jetData.rank) :
    S.pointOfCoordinates σ hσ G l hu t av xv (S.universalFrameCoordinate l') = X l' := by
  subst hx
  have hG : IsUnit G.det := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
  have hdetM : IsUnit S.universalFrameMatrix.det := by
    have h1 : S.universalFrameMatrix = (MvPolynomial.C.comp (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))).mapMatrix
        (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))) := by
      ext i j
      rfl
    rw [h1, ← RingHom.map_det, RingHom.comp_apply]
    apply IsUnit.map
    have hu' := IsLocalization.Away.algebraMap_isUnit (S := MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)
      ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
        (Matrix.of fun a b : Fin S.jetData.rank => (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
        MvPolynomial.C S.f)
    rw [map_mul, map_mul] at hu'
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu')
  let φ : S.ParameterRing →+* B := (S.pointOfCoordinates σ hσ G l hu t av (Matrix.vecMul X G)).toRingHom
  have hM : φ.mapMatrix S.universalFrameMatrix = G :=
    S.pointOfCoordinates_frameMatrix σ hσ G l hu t av (Matrix.vecMul X G)
  have hinv : φ.mapMatrix S.universalFrameMatrix⁻¹ = G⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hM, ← map_mul, Matrix.nonsing_inv_mul _ hdetM, map_one]
  have hv : (φ ∘ fun j => (MvPolynomial.X (some (Sum.inr j)) : S.ParameterRing)) = Matrix.vecMul X G := by
    funext j
    exact S.pointOfCoordinates_coordinate σ hσ G l hu t av (Matrix.vecMul X G) j
  show φ (Matrix.vecMul (fun j => MvPolynomial.X (some (Sum.inr j))) S.universalFrameMatrix⁻¹ l') = X l'
  rw [RingHom.map_vecMul, hv, ← RingHom.mapMatrix_apply, hinv, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hG, Matrix.vecMul_one]

lemma isUnit_scalar_mul_det_of_detl {R : Type u} [CommRing R] (ψ : MvPolynomial S.FrameVariables R →+* B) (h : IsUnit (ψ (S.frameDeterminant R))) :
    IsUnit (ψ (MvPolynomial.X (Sum.inr (Sum.inl ()))) *
      (Matrix.of fun a b : Fin S.jetData.rank => ψ (MvPolynomial.X (Sum.inl (a, b)))).det) := by
  have hmat : ψ.mapMatrix (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial S.FrameVariables R)) =
      Matrix.of fun a b : Fin S.jetData.rank => ψ (MvPolynomial.X (Sum.inl (a, b))) := by
    ext a b
    rfl
  rw [frameDeterminant, map_mul, RingHom.map_det, hmat, mul_comm] at h
  exact h

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
