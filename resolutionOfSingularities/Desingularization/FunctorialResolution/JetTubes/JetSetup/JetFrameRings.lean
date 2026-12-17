import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes MvPolynomial TensorProduct

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

include S in
theorem smooth_jetBaseRing : Algebra.Smooth k (powerSubalgebra k Q.baseIdeal q) := by
  let : Algebra (MvPolynomial (Fin S.dim) k) (powerSubalgebra k Q.baseIdeal q) :=
    (aeval S.etaleCoordinates).toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin S.dim) k) (powerSubalgebra k Q.baseIdeal q) :=
    S.etaleCoordinates_etale
  have : IsScalarTower k (MvPolynomial (Fin S.dim) k) (powerSubalgebra k Q.baseIdeal q) :=
    IsScalarTower.of_algebraMap_eq fun x => ((aeval S.etaleCoordinates).commutes x).symm
  have : Algebra.Smooth k (MvPolynomial (Fin S.dim) k) :=
    Algebra.Smooth.mk inferInstance (Algebra.FinitePresentation.mvPolynomial _ _ _)
  exact Algebra.Smooth.comp k (MvPolynomial (Fin S.dim) k) (powerSubalgebra k Q.baseIdeal q)

theorem smooth_jetFrameRing : Algebra.Smooth k (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) := by
  have := smooth_jetBaseRing S
  have : Algebra.Smooth (powerSubalgebra k Q.baseIdeal q)
      (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank))
        (powerSubalgebra k Q.baseIdeal q)) :=
    Algebra.Smooth.mk inferInstance (Algebra.FinitePresentation.mvPolynomial _ _ _)
  have : Algebra.Smooth k (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank))
      (powerSubalgebra k Q.baseIdeal q)) :=
    Algebra.Smooth.comp k (powerSubalgebra k Q.baseIdeal q) _
  exact Algebra.Smooth.comp k (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank))
    (powerSubalgebra k Q.baseIdeal q)) _

theorem isDomain_jetFrameRing : IsDomain (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) := by
  classical
  have hf : S.f ≠ 0 := by
    intro h
    have hu := S.isUnit_jetLift_f
    rw [h, map_zero, isUnit_zero_iff] at hu
    have : Subsingleton A := subsingleton_of_zero_eq_one hu
    apply (zero_ne_one : (0 : powerSubalgebra k Q.baseIdeal q) ≠ 1)
    apply Subtype.ext
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      ((0 : powerSubalgebra k Q.baseIdeal q) : A ⧸ Q.baseIdeal)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      ((1 : powerSubalgebra k Q.baseIdeal q) : A ⧸ Q.baseIdeal)
    rw [← ha, ← hb, Subsingleton.elim a b]
  have hdet : (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial
      (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det ≠ 0 := by
    have hM : (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial
        (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))) =
        (rename (R := powerSubalgebra k Q.baseIdeal q) some).mapMatrix
          (Matrix.mvPolynomialX (Fin S.jetData.rank) (Fin S.jetData.rank) (powerSubalgebra k Q.baseIdeal q)) := by
      ext i j
      simp [Matrix.mvPolynomialX]
    rw [hM, ← AlgHom.map_det]
    exact (map_ne_zero_iff _ (rename_injective _ (Option.some_injective _))).mpr
      (Matrix.det_mvPolynomialX_ne_zero _ _)
  have hg : (X none * (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial
      (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
      C S.f) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_ne_zero _) hdet) (C_eq_zero.not.mpr hf)
  exact IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
