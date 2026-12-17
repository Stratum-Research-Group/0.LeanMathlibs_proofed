import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeTransport
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

def frameEval (ξ : S.ParameterRing →ₐ[k] Λ) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* Λ :=
  (ξ.toRingHom.comp (MvPolynomial.C : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.ParameterRing)).comp
    (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f))

theorem frameEval_C (ξ : S.ParameterRing →ₐ[k] Λ) (c : powerSubalgebra k Q.baseIdeal q) : S.frameEval ξ (MvPolynomial.C c) = S.baseMap ξ c := by
  rfl

theorem frameEval_eq_eval₂Hom (ξ : S.ParameterRing →ₐ[k] Λ) :
    S.frameEval ξ = MvPolynomial.eval₂Hom (S.baseMap ξ).toRingHom (fun o => S.frameEval ξ (MvPolynomial.X o)) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · rw [MvPolynomial.eval₂Hom_C, S.frameEval_C]
    rfl
  · rw [MvPolynomial.eval₂Hom_X']

theorem frameEval_det (ξ : S.ParameterRing →ₐ[k] Λ) :
    S.frameEval ξ (Matrix.of fun i j : Fin S.jetData.rank =>
      (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det =
      (S.groupMatrix ξ).det := by
  rw [RingHom.map_det]
  congr 1

theorem frameEval_mul_inv (ξ : S.ParameterRing →ₐ[k] Λ) :
    S.frameEval ξ (MvPolynomial.X none) * (S.groupMatrix ξ).det * S.baseMap ξ S.f *
      ξ (MvPolynomial.C (IsLocalization.Away.invSelf ((MvPolynomial.X none : MvPolynomial
        (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) * (Matrix.of fun i j : Fin S.jetData.rank =>
        (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
        MvPolynomial.C S.f) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)) = 1 := by
  rw [← S.frameEval_det ξ, ← S.frameEval_C ξ S.f, ← map_mul, ← map_mul]
  change ξ (MvPolynomial.C (algebraMap _ _ _)) * ξ (MvPolynomial.C _) = 1
  rw [← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]

theorem isUnit_frame_data (ξ : S.ParameterRing →ₐ[k] Λ) :
    IsUnit (S.frameEval ξ (MvPolynomial.X none)) ∧ IsUnit (S.groupMatrix ξ).det ∧ IsUnit (S.baseMap ξ S.f) := by
  have h : IsUnit (S.frameEval ξ (MvPolynomial.X none) * (S.groupMatrix ξ).det * S.baseMap ξ S.f) :=
    (Units.mkOfMulEqOne _ _ (S.frameEval_mul_inv ξ)).isUnit
  rw [IsUnit.mul_iff, IsUnit.mul_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem isUnit_sigma_eval_f (ξ : S.ParameterRing →ₐ[k] Λ) : IsUnit (S.baseMap ξ S.f) := by
  exact (S.isUnit_frame_data ξ).2.2

def frameUnit (ξ : S.ParameterRing →ₐ[k] Λ) : Λˣ := (S.isUnit_frame_data ξ).1.unit

def frameMatrix (ξ : S.ParameterRing →ₐ[k] Λ) : GL (Fin S.jetData.rank) Λ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (S.isUnit_frame_data ξ).2.1).unit

theorem frameMatrix_val (ξ : S.ParameterRing →ₐ[k] Λ) : ((S.frameMatrix ξ : GL (Fin S.jetData.rank) Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) = S.groupMatrix ξ := by
  rfl

theorem frameCoordinates_eq (ξ : S.ParameterRing →ₐ[k] Λ) :
    S.uValues ξ = Matrix.vecMul (S.xValues ξ) (((S.frameMatrix ξ)⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) := by
  rw [Matrix.coe_units_inv, S.frameMatrix_val]
  rfl

theorem coordinateValues_eq (ξ : S.ParameterRing →ₐ[k] Λ) :
    S.coefficientMapValues ξ = fun i => (S.frameUnit ξ : Λ) * invariantEval S.κ S.N (S.baseMap ξ) (S.frameMatrix ξ) i := by
  funext i
  set w := ξ (MvPolynomial.C (IsLocalization.Away.invSelf ((MvPolynomial.X none : MvPolynomial
        (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) * (Matrix.of fun i j : Fin S.jetData.rank =>
        (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
        MvPolynomial.C S.f) : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)) with hw
  have key := S.frameEval_mul_inv ξ
  rw [← hw] at key
  have hinv : (((Matrix.GeneralLinearGroup.det (S.frameMatrix ξ))⁻¹ : Λˣ) : Λ) =
      S.frameEval ξ (MvPolynomial.X none) * S.baseMap ξ S.f * w := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Matrix.GeneralLinearGroup.val_det_apply, S.frameMatrix_val]
    linear_combination key
  have hfe : ∀ p, ξ (MvPolynomial.C (algebraMap
      (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
      (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) p)) = S.frameEval ξ p :=
    fun p => rfl
  have hren : S.frameEval ξ (MvPolynomial.rename some (S.κ i)) =
      MvPolynomial.eval₂ (S.baseMap ξ).toRingHom (fun ij => S.groupMatrix ξ ij.1 ij.2) (S.κ i) := by
    rw [S.frameEval_eq_eval₂Hom ξ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
    rfl
  have hu : ((S.frameUnit ξ : Λˣ) : Λ) = S.frameEval ξ (MvPolynomial.X none) := IsUnit.unit_spec _
  simp only [coefficientMapValues, ofFraction, S.quotient.2.2.2.1 i, orbitCoordinateValue, map_mul, map_pow, ← hw]
  simp only [hfe]
  rw [hren, S.frameEval_C, hu]
  unfold invariantEval
  rw [hinv, S.frameMatrix_val]
  ring

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
