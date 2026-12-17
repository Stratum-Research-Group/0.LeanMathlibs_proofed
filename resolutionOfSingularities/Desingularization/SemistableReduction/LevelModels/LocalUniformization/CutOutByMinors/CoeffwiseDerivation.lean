import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianMinors
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries Finset
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_mul {σ : Type} {R : Subalgebra vk.integer K} {a b : MvPowerSeries σ K} (ha : HasCoeffsIn (R : Set K) a)
    (hb : HasCoeffsIn (R : Set K) b) : HasCoeffsIn (R : Set K) (a * b) := by
  classical
  intro d; rw [coeff_mul]; exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (ha _) (hb _)

theorem hasCoeffsIn_prod {σ ι : Type} {R : Subalgebra vk.integer K} (s : Finset ι) (f : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (R : Set K) (f i)) : HasCoeffsIn (R : Set K) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d; rw [Finset.prod_empty, coeff_one]; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasCoeffsIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasCoeffsIn_submodule_mul {σ : Type} {R : Subalgebra vk.integer K} {T : Submodule R K} {a b : MvPowerSeries σ K}
    (ha : HasCoeffsIn (R : Set K) a) (hb : HasCoeffsIn (T : Set K) b) : HasCoeffsIn (T : Set K) (a * b) := by
  classical
  intro d; rw [coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have := T.smul_mem (⟨_, ha p.1⟩ : R) (hb p.2)
  simpa [Subalgebra.smul_def] using this

theorem hasCoeffsIn_sum {σ ι : Type} {R : Subalgebra vk.integer K} {T : Submodule R K} (s : Finset ι)
    (f : ι → MvPowerSeries σ K) (h : ∀ i ∈ s, HasCoeffsIn (T : Set K) (f i)) :
    HasCoeffsIn (T : Set K) (∑ i ∈ s, f i) := by
  intro d; rw [map_sum]; exact Submodule.sum_mem _ fun i hi => h i hi d

noncomputable def coeffwiseDerivation {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (D : Derivation k K K) : K →ₗ[k] MvPowerSeries σ K where
  toFun g := fun d => D (coeff d (τ g))
  map_add' f g := by funext d; simp only [map_add]; rfl
  map_smul' a f := by
    funext d
    change D (coeff d (τ (a • f))) = a • D (coeff d (τ f))
    rw [map_smul τ, ← algebraMap_smul K a (τ f), MvPowerSeries.coeff_smul, ← smul_eq_mul, algebraMap_smul,
      D.map_smul]

theorem coeff_coeffwiseDerivation {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (D : Derivation k K K) (g : K) (d : σ →₀ ℕ) :
    coeff d (coeffwiseDerivation τ D g) = D (coeff d (τ g)) := rfl

theorem coeffwiseDerivation_mul {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (D : Derivation k K K) (f g : K) :
    coeffwiseDerivation τ D (f * g) = τ f * coeffwiseDerivation τ D g + τ g * coeffwiseDerivation τ D f := by
  classical
  rw [mul_comm (τ g)]
  ext d
  rw [coeff_coeffwiseDerivation, map_mul, map_add, coeff_mul, coeff_mul, coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, coeff_coeffwiseDerivation, coeff_coeffwiseDerivation, smul_eq_mul, smul_eq_mul, mul_comm (coeff p.2 (τ g))]

theorem jacobianMinors_hasCoeffsIn_span {R : Subalgebra vk.integer K} {I : Set K} {c n : ℕ} {t : Fin n → K} {D : Fin n → Derivation k K K}
    (p : LocalPresentation vk K) (hC : IsEtaleCoordinates R t D) (hp : p.PreservesSubalgebra R) (hI : ∀ g ∈ I, HasCoeffsIn I (p.τ g)) :
    ∀ x ∈ jacobianMinors I c D, HasCoeffsIn (span R (jacobianMinors I c D)) (p.τ x) := by
  classical
  let δ : Fin n → K →ₗ[k] MvPowerSeries (Fin p.N) K := fun l => coeffwiseDerivation p.τ (D l)
  have hcoord : ∀ l g, δ l g = ∑ m, p.τ (D m g) * δ l (t m) := fun l g =>
    hC.2.2.2 (MvPowerSeries (Fin p.N) K) p.τ (δ l) (fun f g => coeffwiseDerivation_mul p.τ (D l) f g) g
  let Mat : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin p.N) K) := Matrix.of fun l m => δ l (t m)
  have hMatR : ∀ l m, HasCoeffsIn (R : Set K) (Mat l m) := fun l m d => hC.2.1 l _ (hp _ (hC.1 m) d)
  let Mat' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin p.N) R) :=
    Matrix.of fun l m => fun d => (⟨coeff d (Mat l m), hMatR l m d⟩ : R)
  let φ : MvPowerSeries (Fin p.N) R →+* MvPowerSeries (Fin p.N) K := MvPowerSeries.map R.val.toRingHom
  have hφ : Mat'.map φ = Mat := by
    ext l m d
    rw [Matrix.map_apply, coeff_map]; rfl
  have hc0 : Mat'.map constantCoeff = 1 := by
    ext l m
    have e : ((constantCoeff (Mat' l m) : R) : K) = D l (t m) := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      change D l (coeff 0 (p.τ (t m))) = D l (t m)
      rw [coeff_zero_eq_constantCoeff_apply, p.id0]
    rw [Matrix.map_apply, e, hC.2.2.1, Matrix.one_apply]
    split_ifs <;> simp
  have hdet : IsUnit Mat'.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hc0, Matrix.det_one]
    exact isUnit_one
  let Minv : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin p.N) K) := (Mat'⁻¹).map φ
  have hinv : Minv * Mat = 1 := by
    rw [← hφ, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hMinvR : ∀ a b, HasCoeffsIn (R : Set K) (Minv a b) := fun a b d => by
    show coeff d (φ ((Mat'⁻¹) a b)) ∈ R
    rw [coeff_map]; exact (coeff d ((Mat'⁻¹) a b)).2
  have hu : ∀ g m, p.τ (D m g) = ∑ l, Minv m l * δ l g := by
    intro g m
    have hw : (fun l => δ l g) = Mat.mulVec (fun m => p.τ (D m g)) := by
      ext1 l
      rw [hcoord l g]
      simp only [Matrix.mulVec, dotProduct, Mat, Matrix.of_apply, mul_comm]
    have h1 := congrArg (Minv.mulVec) hw
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h1
    have h2 := congrFun h1 m
    simp only [Matrix.mulVec, dotProduct] at h2
    exact h2.symm
  rintro x ⟨g, ψ, hg, rfl⟩
  have e1 : p.τ (Matrix.of fun i l => D (ψ l) (g i)).det =
      (Matrix.of fun i l => ∑ m, Minv (ψ l) m * δ m (g i)).det := by
    rw [show p.τ _ = p.τ.toRingHom _ from rfl, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i l => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact hu _ _
  rw [e1, det_sum_mul_eq_sum_prod_mul_det (fun l m => Minv (ψ l) m) (fun i m => δ m (g i))]
  refine hasCoeffsIn_sum (T := Submodule.span R (jacobianMinors I c D)) _ _ fun χ _ =>
    hasCoeffsIn_submodule_mul (hasCoeffsIn_prod _ _ fun l _ => hMinvR _ _) ?_
  intro d
  rw [coeff_det]
  refine Submodule.sum_mem _ fun e _ =>
    Submodule.subset_span ⟨fun i => coeff (e i) (p.τ (g i)), χ, fun i => hI _ (hg i) _, ?_⟩
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianFailureLocusIsStable
