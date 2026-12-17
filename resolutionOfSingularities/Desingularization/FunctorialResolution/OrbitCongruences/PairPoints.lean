import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameMatrices
import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.EtaleRigidity
import Desingularization.FunctorialResolution.NormComparison.NormOfPowers
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.OrbitCongruences

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes
open scoped TensorProduct

noncomputable section

section

variable {D : Type u} [CommRing D]

lemma eval₂_sub_eval₂_mem {R ι : Type*} [CommRing R] (I : Ideal D) (σ σ' : R →+* D) (hσ : ∀ c, σ c - σ' c ∈ I)
    (x : ι → D) (p : MvPolynomial ι R) : p.eval₂ σ x - p.eval₂ σ' x ∈ I := by
  rw [← Ideal.Quotient.eq, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext fun c => Ideal.Quotient.eq.2 (hσ c)

lemma coordinateEval_sub_mem {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra k D] {r L : ℕ}
    (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (I : Ideal D) (σ σ' : R →ₐ[k] D)
    (hσ : ∀ c, σ c - σ' c ∈ I) (g : GL (Fin r) D) (i : Fin L) :
    invariantEval κ N σ g i - invariantEval κ N σ' g i ∈ I := by
  unfold invariantEval
  rw [← mul_sub]
  exact I.mul_mem_left _ (eval₂_sub_eval₂_mem I σ.toRingHom σ'.toRingHom (fun c => hσ c) _ _)

def diagonalGL {r : ℕ} (d : Fin r → Dˣ) : GL (Fin r) D :=
  ⟨Matrix.diagonal fun i => (d i : D), Matrix.diagonal fun i => (((d i)⁻¹ : Dˣ) : D),
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩

lemma coe_diagonalGL {r : ℕ} (d : Fin r → Dˣ) :
    ((diagonalGL d : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = Matrix.diagonal fun i => (d i : D) := rfl

lemma exists_eq_add_mul_of_sub_mem_span {x y t : D} (h : x - y ∈ Ideal.span {t}) : ∃ z, x = y + t * z := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 h
  exact ⟨z, by rw [← hz]; ring⟩

lemma exists_eq_add_smul_of_sub_mem_span {ι : Type*} {x y : ι → D} {t : D} (h : ∀ i, x i - y i ∈ Ideal.span {t}) :
    ∃ z : ι → D, x = y + t • z := by
  choose z hz using fun i => exists_eq_add_mul_of_sub_mem_span (h i)
  exact ⟨z, funext fun i => by simp [hz i]⟩

lemma mem_span_of_norm_le {κ : Type u} [Field κ] {x lam : HahnRing κ} (hl : lam ≠ 0) (h : hahnNorm x ≤ hahnNorm lam) :
    x ∈ Ideal.span {lam} :=
  Ideal.mem_span_singleton.2 ((dvd_iff_hahnNorm_le hl).2 h)

lemma span_pow_antitone {t : D} {a b : ℕ} (h : a ≤ b) : Ideal.span {t ^ b} ≤ Ideal.span {t ^ a} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow t h)

end

section

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} {D : Type u} [CommRing D]
  [Algebra k D]

lemma sourceHom_algebraMap (c : k) : sourceMap k R r (algebraMap k R c) = algebraMap k (FrameGroupoidRing k R r) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r),
    MvPolynomial.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
  rfl

lemma targetHom_algebraMap (c : k) : targetMap k R r (algebraMap k R c) = algebraMap k (FrameGroupoidRing k R r) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r),
    MvPolynomial.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  rfl

def pairPointAlgHom (ε : FrameGroupoidRing k R r →+* D) (σ : R →ₐ[k] D) (h : pointSource ε = σ.toRingHom) : FrameGroupoidRing k R r →ₐ[k] D :=
  { toRingHom := ε
    commutes' := fun c => by
      show ε (algebraMap k (FrameGroupoidRing k R r) c) = algebraMap k D c
      rw [← sourceHom_algebraMap]
      exact (RingHom.congr_fun h (algebraMap k R c)).trans (σ.commutes c) }

def targetAlgHom (ε : FrameGroupoidRing k R r →+* D) (σ : R →ₐ[k] D) (h : pointSource ε = σ.toRingHom) : R →ₐ[k] D :=
  { toRingHom := pointTarget ε
    commutes' := fun c => by
      show ε (targetMap k R r (algebraMap k R c)) = algebraMap k D c
      rw [targetHom_algebraMap]
      exact (pairPointAlgHom ε σ h).commutes c }

lemma isUnit_det_matrix (ε : FrameGroupoidRing k R r →+* D) : IsUnit (pointMatrix ε).det := by
  have h1 : (pointMatrix ε).det = ε (algebraMap _ (FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det) := by
    rw [RingHom.map_det, RingHom.map_det]; rfl
  rw [h1]
  exact (IsLocalization.Away.algebraMap_isUnit _).map ε

def matrixGL (ε : FrameGroupoidRing k R r →+* D) : GL (Fin r) D := Matrix.nonsingInvUnit (pointMatrix ε) (isUnit_det_matrix ε)

lemma coe_matrixGL (ε : FrameGroupoidRing k R r →+* D) : ((matrixGL ε : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = pointMatrix ε := rfl

def mkPairPointPolynomial (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) :
    MvPolynomial (Fin r × Fin r) (R ⊗[k] R) →+* D :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap σ σ').toRingHom (fun ij => g ij.1 ij.2)

lemma mkPairPointPolynomial_det (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) :
    mkPairPointPolynomial σ σ' g (genericMatrixPolynomial k R r).det = g.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [mkPairPointPolynomial, genericMatrixPolynomial]

def mkPairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) : FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det (g := mkPairPointPolynomial σ σ' g) (by rw [mkPairPointPolynomial_det]; exact hg)

lemma source_mkPairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointSource (mkPairPoint σ σ' g hg) = σ.toRingHom := by
  ext c
  simp [pointSource, sourceMap, mkPairPoint, IsLocalization.Away.lift_eq, mkPairPointPolynomial]

lemma target_mkPairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointTarget (mkPairPoint σ σ' g hg) = σ'.toRingHom := by
  ext c
  simp [pointTarget, targetMap, mkPairPoint, IsLocalization.Away.lift_eq, mkPairPointPolynomial]

lemma matrix_mkPairPoint (σ σ' : R →ₐ[k] D) (g : Matrix (Fin r) (Fin r) D) (hg : IsUnit g.det) :
    pointMatrix (mkPairPoint σ σ' g hg) = g := by
  ext i j
  simp only [pointMatrix, genericMatrix, Matrix.map_apply]
  rw [mkPairPoint, IsLocalization.Away.lift_eq]
  simp [mkPairPointPolynomial, genericMatrixPolynomial]

end

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

section

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ]

lemma rep_eval_mul (g₀ g₁ : GL (Fin S.jetData.rank) Λ) (u u' v v' : Λˣ) :
    representationEval S.ρ (g₀ * g₁) (u * u') (v * v') = representationEval S.ρ g₀ u v * representationEval S.ρ g₁ u' v' :=
  (S.quotient.2.2.1 Λ).1 g₀ g₁ u u' v v'

lemma rep_eval_scalar (v : Λˣ) : representationEval S.ρ 1 1 v = (v : Λ) • (1 : Matrix (Fin S.L) (Fin S.L) Λ) :=
  (S.quotient.2.2.1 Λ).2.1 v

lemma rep_eval_one : representationEval S.ρ (1 : GL (Fin S.jetData.rank) Λ) 1 1 = 1 := by
  rw [rep_eval_scalar S, Units.val_one, one_smul]

lemma rep_eval_mulVec_split_v (g₀ : GL (Fin S.jetData.rank) Λ) (u v : Λˣ) (b : Fin S.L → Λ) :
    (representationEval S.ρ g₀ u v).mulVec b = (v : Λ) • (representationEval S.ρ g₀ u 1).mulVec b := by
  have h := rep_eval_mul S g₀ 1 u 1 1 v
  simp only [mul_one, one_mul] at h
  rw [h, rep_eval_scalar S, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]

lemma rep_eval_mulVec_split_u (g₀ : GL (Fin S.jetData.rank) Λ) (u : Λˣ) (b : Fin S.L → Λ) :
    (representationEval S.ρ g₀ u 1).mulVec b = (representationEval S.ρ 1 u 1).mulVec ((representationEval S.ρ g₀ 1 1).mulVec b) := by
  have h := rep_eval_mul S 1 g₀ u 1 1 1
  simp only [mul_one, one_mul] at h
  rw [h, Matrix.mulVec_mulVec]

end

variable {κ : Type u} [Field κ] [Algebra k κ]

def pointAlgHom (P : Q.FibrePoint (HahnRing κ))
    (hk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) :
    powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ :=
  { toRingHom := S.sectionAt P
    commutes' := fun c => by
      show P.eval (algebraMap A Q.bigradedAlgebra (S.jetLift (algebraMap k _ c))) = _
      rw [S.jetLift.commutes]
      exact hk c }

lemma firstCoordinates_eq_coordinateEval (P : Q.FibrePoint (HahnRing κ))
    (hk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) :
    S.kappaCoordinatesAt P = invariantEval S.κ S.N (pointAlgHom S P hk) 1 := by
  funext i
  simp only [JetSetup.kappaCoordinatesAt, invariantEval, map_one, inv_one, Units.val_one, one_pow, one_mul, Matrix.one_apply]
  rfl

lemma action_initialPoint (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) :
    S.actOnPoint g₀ u v t₁ tx (S.basePointCoordinates P t) =
      Sum.elim ((representationEval S.ρ g₀ u v).mulVec (S.kappaCoordinatesAt P) + ((u : HahnRing κ) * t) ^ S.M • t₁)
        (Sum.elim (fun _ => (u : HahnRing κ) * t)
          (Matrix.vecMul (S.jetVectorAt P) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) +
            ((u : HahnRing κ) * t) ^ S.M • tx)) := rfl

end

end Desingularization.FunctorialResolution.OrbitCongruences
