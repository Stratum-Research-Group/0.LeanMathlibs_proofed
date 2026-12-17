import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees TensorProduct

noncomputable section

def JetGroupoidData (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (J : JetPresentation R)
    (I : Ideal (FrameGroupoidRing k R J.rank)) (f₀ f : R) (L N : ℕ) (n₀ : ℤ)
    (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables J.rank) k)) (IB aB : Ideal (MvPolynomial (Fin L) k))
    (κ : Fin L → MvPolynomial (Fin J.rank × Fin J.rank) R) (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R J.rank f) : Prop :=
  f₀ ≠ 0 ∧ (sourceAway k R J.rank I f₀).Smooth ∧ (targetAway k R J.rank I f₀).Smooth ∧
  IsSubgroupoidAway k R J.rank f₀ (separablePart k R J.rank I) ∧
  ContainsWeightedTorus k R J.rank (fun i => (J.degree i).1 + (J.degree i).2) (separablePart k R J.rank I) ∧
  ActionCommutes k R J.rank (fun i => (J.degree i).2) I ∧
  (∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (x : FrameGroupoidRing k R J.rank →+* Λ),
    IsPointOf (separablePart k R J.rank I) x → ∃ ε : J.BasisChange Λ, ε.source = pointSource x ∧ ε.target = pointTarget x ∧ ε.matrix = pointMatrix x) ∧
  QuotientConditions k R J.rank (fun i => (J.degree i).2) I f₀ f L N n₀ ρ IB aB κ c1 ∧ IsStablePair ρ IB aB

def JetGroupoidDataExists : Prop :=
  ∀ (k R : Type u) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.Smooth k R] (J : JetPresentation R),
    ∃ (f₀ f : R) (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables J.rank) k))
      (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin J.rank × Fin J.rank) R)
      (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R J.rank f),
      JetGroupoidData k R J (J.basisChangeIdeal k) f₀ f L N n₀ ρ IB aB κ c1

def JetGroupoidDataAfterLocalization : Prop :=
  ∀ (k R : Type u) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.Smooth k R] (J : JetPresentation R),
    ∃ f : R, f ≠ 0 ∧
      ∀ (R' : Type u) [CommRing R'] [IsDomain R'] [Algebra k R'] (φ : R →ₐ[k] R'),
        @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra →
        ∃ (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables J.rank) k))
          (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin J.rank × Fin J.rank) R')
          (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R' J.rank 1),
          JetGroupoidData k R' (J.map (φ : R →+* R')) ((J.map (φ : R →+* R')).basisChangeIdeal k) 1 1 L N n₀ ρ IB aB κ c1

def FrobeniusSectionLiftsResidue : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) (q m : ℕ), m ≠ 0 →
    ∀ (κ' : powerSubalgebra k IS q →ₐ[k] A ⧸ IS ^ m) (σV : powerSubalgebra k IS q →ₐ[k] A),
    (∀ x : A, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k IS q x⟩ = Ideal.Quotient.mk _ (x ^ q)) →
    (∀ c, Ideal.Quotient.mk (IS ^ m) (σV c) = κ' c) →
    ∀ c : powerSubalgebra k IS q, Ideal.Quotient.mk IS (σV c) = (c : A ⧸ IS) ∧ (c ≠ 0 → σV c ∉ IS)

section

variable {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

def pairRingMap (φ : R →ₐ[k] R') (r : ℕ) : FrameGroupoidRing k R r →+* FrameGroupoidRing k R' r :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det
    (g := (algebraMap (MvPolynomial (Fin r × Fin r) (R' ⊗[k] R')) (FrameGroupoidRing k R' r)).comp
      (MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom)) (by
      have h : (MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom) (genericMatrixPolynomial k R r).det =
          (genericMatrixPolynomial k R' r).det := by
        rw [RingHom.map_det]; congr 1; ext i j; simp [genericMatrixPolynomial]
      rw [RingHom.comp_apply, h]
      exact IsLocalization.Away.algebraMap_isUnit _)

variable {D : Type u} [CommRing D]

theorem src_comp_pairRingMap (φ : R →ₐ[k] R') (r : ℕ) (x : FrameGroupoidRing k R' r →+* D) :
    pointSource (x.comp (pairRingMap φ r)) = (pointSource x).comp (φ : R →+* R') := by
  ext a
  simp [pointSource, sourceMap, pairRingMap, IsLocalization.Away.lift_eq]

theorem tgt_comp_pairRingMap (φ : R →ₐ[k] R') (r : ℕ) (x : FrameGroupoidRing k R' r →+* D) :
    pointTarget (x.comp (pairRingMap φ r)) = (pointTarget x).comp (φ : R →+* R') := by
  ext a
  simp [pointTarget, targetMap, pairRingMap, IsLocalization.Away.lift_eq]

theorem mat_comp_pairRingMap (φ : R →ₐ[k] R') (r : ℕ) (x : FrameGroupoidRing k R' r →+* D) :
    pointMatrix (x.comp (pairRingMap φ r)) = pointMatrix x := by
  ext i j
  simp only [pointMatrix, genericMatrix, genericMatrixPolynomial, Matrix.map_apply, Matrix.of_apply]
  rw [RingHom.comp_apply, pairRingMap, IsLocalization.Away.lift_eq]
  simp

end

def GroupoidPointsLocalize : Prop :=
  ∀ (k R R' : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing R'] [IsDomain R'] [Algebra k R']
    (φ : R →ₐ[k] R') (f : R), f ≠ 0 → @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra →
    ∀ (r : ℕ) (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r)),
    (∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D), IsPointOf I' x ↔ IsPointOf I (x.comp (pairRingMap φ r))) →
    ∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D),
      IsPointOf (separablePart k R' r I') x ↔ IsPointOf (separablePart k R r I) (x.comp (pairRingMap φ r))

def GroupoidSmoothnessLocalizes : Prop :=
  ∀ (k R R' : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing R'] [IsDomain R'] [Algebra k R']
    (φ : R →ₐ[k] R') (f : R), f ≠ 0 → @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra →
    ∀ (r : ℕ) (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r)),
    (∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D),
      IsPointOf (separablePart k R' r I') x ↔ IsPointOf (separablePart k R r I) (x.comp (pairRingMap φ r))) →
    ∀ f₀ : R, f₀ ∣ f → (sourceAway k R r I f₀).Smooth → (targetAway k R r I f₀).Smooth →
      (sourceAway k R' r I' 1).Smooth ∧ (targetAway k R' r I' 1).Smooth

def QuotientPresentationLocalizes : Prop :=
  ∀ (k R R' : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing R'] [IsDomain R'] [Algebra k R']
    (φ : R →ₐ[k] R') (f : R), @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra →
    ∀ (r : ℕ) (e' : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r)),
    (∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D),
      IsPointOf (separablePart k R' r I') x ↔ IsPointOf (separablePart k R r I) (x.comp (pairRingMap φ r))) →
    ∀ (f₀ : R) (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
      (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin r × Fin r) R)
      (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f),
      QuotientConditions k R r e' I f₀ f L N n₀ ρ IB aB κ c1 →
      ∃ (κ' : Fin L → MvPolynomial (Fin r × Fin r) R') (c1' : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R' r 1),
        QuotientConditions k R' r e' I' 1 1 L N n₀ ρ IB aB κ' c1'

end

end Desingularization.FunctorialResolution
