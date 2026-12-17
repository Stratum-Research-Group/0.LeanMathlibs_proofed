import Desingularization.SemistableReduction.PolydiscInvariance.TransportDerivationBounds
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.Charts.LogJacobian
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] {n : ℕ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def derivativeMatrix (hL : IsImageField P L) {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q) (C : MonomialChart (normValuation Ω) L)
    (σ : Fin n ≃ C.CoordinateIndex) : Matrix C.CoordinateIndex C.CoordinateIndex Ω :=
  Matrix.of fun i l => transportDerivation (equivImage P L hL) (coeffDerivation q hq (σ.symm i)) (coordInField C l) / C.logNormalizer l

theorem det_derivativeMatrix_ne_zero (hD : Desingularization.SemistableReduction.Charts.DualDerivationsExistUnique k Ω (normValuation Ω)) (hL : IsImageField P L) {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q)
    {x : Fin n → K} {ε : Fin n → Bool} (hT : TranslatesCoords q x ε X 1) (hx : ∀ i, ε i = true → x i ≠ 0)
    (C : MonomialChart (normValuation Ω) L) (σ : Fin n ≃ C.CoordinateIndex) : (derivativeMatrix hL hq C σ).det ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := (hD L C).1
  have hexp := ((hD L C).2 d hd).2.2.2.2
  have hmul : derivativeMatrix hL hq C σ * Matrix.of (fun l m => d l (equivImage P L hL (x (σ.symm m)))) =
      Matrix.diagonal (fun m => if ε (σ.symm m) then P (x (σ.symm m)) else 1) := by
    ext i m
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have h1 := hexp (transportDerivation (equivImage P L hL) (coeffDerivation q hq (σ.symm i))) (coordInField C) (fun _ => rfl)
      (equivImage P L hL (x (σ.symm m)))
    rw [transportDerivation_equivImage_of_translatesCoords hL hq hT] at h1
    simp only [derivativeMatrix, Matrix.of_apply]
    rw [← h1]
    simp only [σ.symm.injective.eq_iff]
    by_cases h : i = m <;> simp [h]
  have hc : (Matrix.diagonal (fun m => if ε (σ.symm m) then P (x (σ.symm m)) else 1)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun m _ => ?_
    split_ifs with h
    · exact (map_ne_zero P).2 (hx _ h)
    · exact one_ne_zero
  intro h0
  apply hc
  rw [← hmul, Matrix.det_mul, h0, zero_mul]

theorem norm_det_derivativeMatrix_le (hD : Desingularization.SemistableReduction.Charts.DualDerivationsExistUnique k Ω (normValuation Ω)) (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    {q : SeriesAlgHom k K (Fin n)} (hq : IsDeformation q) {r : ℝ} (hr : 0 < r) (hF : IsInvariantUnderPolydisc η (fun _ => r) q)
    (C : MonomialChart (normValuation Ω) L) (σ : Fin n ≃ C.CoordinateIndex) (C' : MonomialChart (normValuation Ω) L) (J : Ω) (hJ : C.IsLogJacobian C' J) :
    ‖(derivativeMatrix hL hq C σ).det‖ ≤ (Fintype.card (Equiv.Perm C.CoordinateIndex) : ℝ) * (1 / r) ^ Fintype.card C.CoordinateIndex * ‖J‖ := by
  classical
  obtain ⟨e', d', τ, hd', hτ, rfl⟩ := hJ
  obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  rw [of_div_logNormalizer_eq_jacobianMatrix_submatrix]
  let B : Matrix C.CoordinateIndex C'.CoordinateIndex Ω :=
    Matrix.of fun i j => transportDerivation (equivImage P L hL) (coeffDerivation q hq (σ.symm i)) (coordInField C' j) / C'.logNormalizer j
  have hch := det_submatrix_eq_mul_of_entrywise_mul (derivativeMatrix hL hq C σ) B (jacobianMatrix C d' (coordInField C)).transpose (fun i l => by
      simp only [derivativeMatrix, B, Matrix.of_apply, Matrix.transpose_apply, jacobianMatrix]
      rw [derivation_div_eq_sum_dual_mul hD C' hd' (τ := coordInField C') (fun j => rfl)]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _) e' (Equiv.refl _)
  have e1 : (derivativeMatrix hL hq C σ).submatrix id (Equiv.refl C.CoordinateIndex) = derivativeMatrix hL hq C σ := by ext; rfl
  have e2 : ((jacobianMatrix C d' (coordInField C)).transpose.submatrix e' (Equiv.refl C.CoordinateIndex)).det =
      ((jacobianMatrix C d' (coordInField C)).submatrix id e').det := by
    rw [← Matrix.det_transpose]; rfl
  rw [e1, e2] at hch
  rw [hch, norm_mul]
  gcongr
  apply norm_det_le
  intro i j
  exact norm_transportDerivation_div_logNormalizer_le hP hL hq hr hF C' _ _

end Desingularization.SemistableReduction.CubeTranslations.TransportDerivation
